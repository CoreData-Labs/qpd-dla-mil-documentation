# Downloads every QPL/QML PDF from the DLA Qualified Products Database into PDFs/
# Setup:  pip install playwright && playwright install chromium
# Run:    python main.py   (Python 3.10 or newer)
# Log in by hand once; the script then saves it in assist_data/chromium_profile/saved_login.json (plain text)

import base64  # Decodes the PDF data returned by the page
import hashlib  # Makes short hashes for unusual filenames
import logging  # Writes console messages
import os  # Renames finished files safely
import json  # Reads and writes the saved log-in file
import re  # Matches text patterns
import sys  # Gives access to the console and exit code
import time  # Handles pauses and timing
from pathlib import Path  # Handles file paths
from urllib.parse import parse_qs, urljoin, urlparse  # Takes web addresses apart

from playwright.sync_api import (
    BrowserContext,
    Dialog,
    Page,
    Playwright,
    sync_playwright,
)  # Playwright browser types
from playwright.sync_api import Error as PlaywrightError  # Playwright's general error

# ---------------------------------------------------------------------------
# Settings
# ---------------------------------------------------------------------------
ASSIST_START_URL = "https://assist.dla.mil/online/start/"  # Log-in start page
ASSIST_WELCOME_URL = (
    "https://assist.dla.mil/online/login/welcome.cfm"  # Page shown after log-in
)
QPD_REDIRECT_URL = (
    "https://assist.dla.mil/online/start/qpd_redir.cfm"  # Backup route to QPD
)
PDF_LISTING_URL = (
    "https://qpd.dla.mil/download/pdf/default.aspx"  # Backup route to the PDF list
)

SCRIPT_FOLDER = Path(__file__).resolve().parent  # Folder that holds this script
PDF_FOLDER = SCRIPT_FOLDER / "PDFs"  # Where PDFs are saved
BROWSER_PROFILE_FOLDER = (
    SCRIPT_FOLDER / "assist_data" / "chromium_profile"
)  # Where Chromium keeps its session

NAVIGATION_TIMEOUT_MS = 120_000  # Page load limit in milliseconds
DOWNLOAD_TIMEOUT_MS = 600_000  # Single download limit in milliseconds
MANUAL_LOGIN_TIMEOUT_SECONDS = 1800  # Time allowed for a manual log-in
NAVIGATION_ATTEMPTS = 3  # Tries per page load
DOWNLOAD_ATTEMPTS = 3  # Tries per PDF
PAGE_ATTEMPTS = 4  # Tries per results page
BROWSER_RESTARTS = 3  # Tries per browser session
SECONDS_BETWEEN_DOWNLOADS = 0.5  # Short pause between downloads
FAILURES_BEFORE_SESSION_CHECK = 5  # Failures in a row that trigger a fresh session

SAVED_LOGIN_FILE = (
    BROWSER_PROFILE_FOLDER / "saved_login.json"
)  # Saved username and password (plain text)
PASSWORD_SELECTOR = "input[type='password']"  # Password box
LOGOUT_SELECTOR = "a[href*='logout' i]"  # Log-out link (proves a session exists)
QPD_LINK_SELECTOR = (
    "a[title='Qualified Products Database']"  # QPD link on the welcome page
)
PDF_TAB_SELECTOR = "#Top1_TABPDFdownloadLink"  # PDF Download tab
PDF_LINK_SELECTOR = "#gvPdf a[href*='binary_data.aspx' i]"  # PDF links in the table
NEXT_BUTTON_SELECTOR = "input[type='image'][id$='lbtnNext']"  # Next page button

CONSENT_TEXT_PATTERN = re.compile(  # Words that identify a consent notice
    r"consent|u\.?s\.? government|terms of use|authorized use|monitoring|security notice|disclaimer",
    re.I,  # The list of those words, ignoring case
)  # End of the pattern
CONSENT_BUTTON_PATTERN = re.compile(
    r"^\s*(yes|ok|i agree|agree|i accept|accept|continue|proceed|acknowledge)\s*$", re.I
)  # Button labels that accept a notice

logger = logging.getLogger("dla_qpd_scraper")  # Logger for this script
# True after the saved password was sent and no log-in has been confirmed yet
login_state = {
    "unconfirmed_submission": False
}  # Prevents sending a rejected password repeatedly
typed_login = {}  # What was typed, held in memory until the log-in succeeds
LOGIN_CAPTURE_SCRIPT = """  // JavaScript that notes what is typed into the log-in form
document.addEventListener('input', () => {  // Runs whenever a field changes
    if (location.protocol !== 'https:' || location.hostname !== 'assist.dla.mil') return;  // ASSIST only
    const password = document.querySelector('input[type=password]');  // Find the password box
    if (!password || !password.form) return;  // Not a log-in form
    const username = password.form.querySelector('input[type=text], input[type=email], input:not([type])');  // Username box
    if (username && username.value && password.value) window.rememberLogin(username.value, password.value);  // Send both
}, true);  // Listen before the page's own scripts
"""  # End of the JavaScript


class SessionExpiredError(Exception):  # Raised when the site asks for log-in again
    pass  # Nothing extra is needed


class Statistics:  # Totals for the final summary

    def __init__(self) -> None:  # Creates empty totals
        self.pages: set[int] = set()  # Page numbers processed
        self.discovered: set[str] = set()  # Filenames found
        self.downloaded: set[str] = set()  # Filenames downloaded
        self.skipped: set[str] = set()  # Filenames already on disk
        self.failed: set[str] = set()  # Filenames that failed
        self.total_pages = 0  # Page count shown by the site
        self.completed = False  # Becomes True after the last page


def configure_logging() -> None:  # Sets up console-only logging
    logging.basicConfig(  # Configure the logging module
        level=logging.DEBUG,  # Show every message
        format="%(asctime)s [%(levelname)s] %(funcName)s: %(message)s",  # Time, level, function and message
        stream=sys.stdout,  # Print to the console
    )  # End of configuration


# ---------------------------------------------------------------------------
# Browser
# ---------------------------------------------------------------------------
def handle_dialog(dialog: Dialog) -> None:  # Answers JavaScript pop-ups
    logger.info("Browser dialog: %s", dialog.message[:200])  # Record the pop-up text
    if CONSENT_TEXT_PATTERN.search(dialog.message):  # Is it a consent question?
        dialog.accept()  # Yes: click OK
    else:  # Anything else
        dialog.dismiss()  # Is dismissed


def launch_browser(playwright: Playwright) -> BrowserContext:  # Starts Chromium
    BROWSER_PROFILE_FOLDER.mkdir(
        parents=True, exist_ok=True
    )  # Create the profile folder if missing
    context = playwright.chromium.launch_persistent_context(  # Launch Chromium with a saved profile
        user_data_dir=str(BROWSER_PROFILE_FOLDER),  # Profile location
        headless=False,  # Show the window
        no_viewport=True,  # Use the full window size
        args=["--start-maximized"],  # Open maximized
        ignore_default_args=[
            "--enable-automation"
        ],  # Lets the "Save password?" popup behave normally
    )  # End of launch options
    logger.info(
        "Started Chromium with profile %s", BROWSER_PROFILE_FOLDER
    )  # Record the start
    context.set_default_timeout(NAVIGATION_TIMEOUT_MS)  # Default wait limit
    context.expose_binding(
        "rememberLogin", remember_typed_login
    )  # Lets the page hand over what was typed
    context.add_init_script(
        LOGIN_CAPTURE_SCRIPT
    )  # Watches the log-in form on every page
    context.on(
        "page", lambda new_page: new_page.on("dialog", handle_dialog)
    )  # Handle pop-ups in new tabs
    for existing_page in context.pages:  # For each tab already open
        existing_page.on("dialog", handle_dialog)  # Handle its pop-ups too
    return context  # Give the browser back


def navigate_with_retries(page: Page, url: str) -> None:  # Opens a page with retries
    for attempt in range(1, NAVIGATION_ATTEMPTS + 1):  # Try several times
        try:  # Attempt the load
            logger.info(
                "Navigating to %s (attempt %d)", url, attempt
            )  # Record the address
            response = page.goto(
                url, wait_until="domcontentloaded", timeout=NAVIGATION_TIMEOUT_MS
            )  # Load the page
            status = response.status if response else None  # Read the HTTP status
            logger.debug(
                "Response status %s, now at %s", status, page.url
            )  # Record the result
            if status and (
                status >= 500 or status == 429
            ):  # Server error or rate limit?
                raise PlaywrightError(f"HTTP {status}")  # Treat it as a failure
            return  # Success
        except PlaywrightError as error:  # The load failed
            logger.warning("Navigation failed: %s", error)  # Record why
            if attempt == NAVIGATION_ATTEMPTS:  # Was that the last try?
                raise  # Pass the error on
            time.sleep(5 * attempt)  # Wait longer each time


# ---------------------------------------------------------------------------
# Consent and authentication
# ---------------------------------------------------------------------------
def accept_consent(page: Page) -> bool:  # Clicks Yes/Agree/OK on consent notices
    try:  # The page may still be changing
        if not CONSENT_TEXT_PATTERN.search(
            page.locator("body").inner_text(timeout=5000)
        ):  # Does the page look like a notice?
            return False  # No: do nothing
        controls = page.locator(
            "input[type='submit'], input[type='button'], button, a"
        )  # Collect buttons and links
        for index in range(controls.count()):  # Look at each one
            control = controls.nth(index)  # Pick one
            if not control.is_visible():  # Skip hidden ones
                continue  # Move to the next
            label = control.get_attribute("value") or control.inner_text(
                timeout=2000
            )  # Read its label
            if CONSENT_BUTTON_PATTERN.match(label or ""):  # Is it an accept button?
                logger.info(
                    "Accepting consent notice with button: %s", label.strip()
                )  # Record the click
                control.click(timeout=10_000)  # Click it
                page.wait_for_load_state("domcontentloaded")  # Wait for the next page
                page.wait_for_timeout(1000)  # Let it settle
                return True  # Report that it was accepted
    except PlaywrightError as error:  # Inspection failed
        logger.debug(
            "Consent check will be repeated if needed: %s", error
        )  # Record it and carry on
    return False  # Nothing was accepted


def is_logged_in(page: Page) -> bool:  # Checks for proof of a log-in
    try:  # The page may be loading
        if (
            urlparse(page.url).hostname != "assist.dla.mil"
            or page.locator(PASSWORD_SELECTOR).count()
        ):  # Wrong site, or a password box is showing
            return False  # Not logged in
        if page.locator(LOGOUT_SELECTOR).count():  # A log-out link exists
            return True  # Logged in
        return (
            "welcome.cfm" in page.url.lower()
            and page.locator(QPD_LINK_SELECTOR).count() > 0
        )  # Otherwise require the welcome page with the QPD link
    except PlaywrightError:  # Page could not be read
        return False  # Assume not logged in


def remember_typed_login(
    source: dict, username: str, password: str
) -> None:  # Receives the typed log-in
    address = urlparse(source["frame"].url)  # Which page sent it
    if (
        address.scheme == "https" and address.hostname == "assist.dla.mil"
    ):  # Accept ASSIST only
        typed_login.update(
            username=username, password=password
        )  # Keep it in memory for now


def load_credentials() -> tuple[str, str] | None:  # Reads the saved log-in
    try:  # The file may be missing or damaged
        saved = json.loads(
            SAVED_LOGIN_FILE.read_text(encoding="utf-8")
        )  # Read and decode the file
        return saved["username"], saved["password"]  # Give both back
    except (OSError, ValueError, KeyError, TypeError) as error:  # No usable file
        logger.debug(
            "No usable saved log-in (%s).", type(error).__name__
        )  # Never print its contents
        return None  # Nothing to use


def save_typed_login() -> None:  # Saves the log-in after it has worked
    if not typed_login:  # Nothing was typed?
        return  # Nothing to save
    try:  # Writing may fail
        descriptor = os.open(
            SAVED_LOGIN_FILE, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600
        )  # Owner-only on Linux and macOS
        with os.fdopen(
            descriptor, "w", encoding="utf-8"
        ) as login_file:  # Open it for writing
            json.dump(typed_login, login_file)  # Store both values
        logger.info(
            "Log-in saved automatically to %s", SAVED_LOGIN_FILE
        )  # Confirm without showing it
        typed_login.clear()  # Remove it from memory
    except OSError as error:  # The file could not be written
        logger.warning("Could not save the log-in: %s", error)  # Explain


def submit_saved_password(page: Page) -> None:  # Logs in with the saved details
    if login_state["unconfirmed_submission"]:  # Already sent without success?
        return  # Do not send again (avoids account lockout)
    try:  # The form may be changing
        address = urlparse(page.url)  # Take the address apart
        if (
            address.scheme != "https" or address.hostname != "assist.dla.mil"
        ):  # Only the real ASSIST site
            return  # Otherwise stop
        password_field = page.locator(
            PASSWORD_SELECTOR + ":visible"
        ).first  # Find the password box
        if not password_field.count():  # None visible?
            return  # Stop
        credentials = load_credentials()  # Load the saved log-in
        if not credentials:  # Nothing saved?
            return  # Stop
        form = (
            page.locator("form").filter(has=page.locator(PASSWORD_SELECTOR)).first
        )  # Find the log-in form
        username_field = form.locator(
            "input[type='text']:visible, input[type='email']:visible, input:not([type]):visible"
        )  # Username box
        username_field.first.fill(credentials[0], timeout=10_000)  # Type the username
        password_field.fill(credentials[1], timeout=10_000)  # Type the password
        login_state["unconfirmed_submission"] = True  # Remember that it was sent
        logger.info("Submitting the saved log-in.")  # Record the attempt
        password_field.press("Enter")  # Press Enter
        page.wait_for_timeout(3000)  # Wait for the response
    except PlaywrightError as error:  # Something failed
        logger.warning(
            "Automatic log-in failed (%s). Log in by hand.", type(error).__name__
        )  # Never print the details


def authenticate(context: BrowserContext, page: Page) -> Page:  # Gets a logged-in tab
    navigate_with_retries(page, ASSIST_START_URL)  # Open ASSIST
    accept_consent(page)  # Accept any notice
    # A still-valid session is easiest to confirm on the welcome page
    if (
        not is_logged_in(page) and not page.locator(PASSWORD_SELECTOR).count()
    ):  # No session and no form yet?
        navigate_with_retries(page, ASSIST_WELCOME_URL)  # Check the welcome page
        accept_consent(page)  # Accept any notice
        if (
            not is_logged_in(page) and not page.locator(PASSWORD_SELECTOR).count()
        ):  # Still neither?
            navigate_with_retries(page, ASSIST_START_URL)  # Return to the start page
            accept_consent(page)  # Accept any notice

    deadline = time.monotonic() + MANUAL_LOGIN_TIMEOUT_SECONDS  # When to give up
    announced_at = time.monotonic() + 15  # When to remind you
    while time.monotonic() < deadline:  # Keep checking until then
        if not context.pages:  # No tabs left?
            raise PlaywrightError(
                "All browser tabs were closed during log-in"
            )  # Report it
        for tab in list(context.pages):  # Check every tab
            if is_logged_in(tab):  # Logged in here?
                logger.info("Authentication confirmed at %s", tab.url)  # Say so
                login_state["unconfirmed_submission"] = False  # The password worked
                save_typed_login()  # Save what was typed, now that it worked
                return tab  # Use this tab
            accept_consent(tab)  # Accept any notice
            submit_saved_password(tab)  # Try the saved log-in
        if time.monotonic() >= announced_at:  # Time for a reminder?
            logger.info(
                "WAITING FOR YOU: log in in the browser window. Scraping starts automatically."
            )  # Ask you to log in
            announced_at = time.monotonic() + 60  # Remind again in a minute
        context.pages[0].wait_for_timeout(1000)  # Wait one second
    raise RuntimeError("Log-in was not completed in time")  # Gave up


def open_pdf_listing(context: BrowserContext) -> Page:  # Navigates to the PDF list
    page = (
        context.pages[0] if context.pages else context.new_page()
    )  # Use the first tab
    page = authenticate(context, page)  # Log in
    if "welcome.cfm" not in page.url.lower():  # Not on the welcome page?
        navigate_with_retries(page, ASSIST_WELCOME_URL)  # Go there
        accept_consent(page)  # Accept any notice

    try:  # QPD normally opens a new tab
        with context.expect_page(timeout=30_000) as new_tab:  # Watch for that tab
            page.locator(QPD_LINK_SELECTOR).first.click(
                timeout=30_000
            )  # Click the QPD link
        qpd_page = new_tab.value  # Take the new tab
        qpd_page.wait_for_load_state("domcontentloaded")  # Wait for it to load
    except PlaywrightError as error:  # No tab appeared
        logger.warning(
            "QPD link did not open a tab (%s). Using the redirect URL.", error
        )  # Record it
        qpd_page = page  # Reuse this tab
        navigate_with_retries(qpd_page, QPD_REDIRECT_URL)  # Use the redirect address
    accept_consent(qpd_page)  # Accept any notice
    qpd_page.wait_for_url(
        re.compile(r"^https://qpd\.dla\.mil/", re.I)
    )  # Confirm we reached QPD
    logger.info("Reached QPD: %s", qpd_page.url)  # Record it

    try:  # Open the PDF section
        qpd_page.locator(PDF_TAB_SELECTOR).click(timeout=30_000)  # Click the tab
        qpd_page.wait_for_url(
            re.compile(r"download/pdf/default\.aspx", re.I)
        )  # Wait for the list address
    except PlaywrightError as error:  # Clicking failed
        logger.warning(
            "PDF Download tab failed (%s). Opening it directly.", error
        )  # Record it
        navigate_with_retries(qpd_page, PDF_LISTING_URL)  # Open the address directly
    accept_consent(qpd_page)  # Accept any notice
    qpd_page.locator(PDF_LINK_SELECTOR).first.wait_for()  # Wait for the first PDF link
    logger.info("PDF Download page is ready.")  # Record success
    return qpd_page  # Give back the list tab


# ---------------------------------------------------------------------------
# Filenames and validation
# ---------------------------------------------------------------------------
def sanitize_filename(original_name: str) -> str:  # Makes a safe, repeatable filename
    stem = re.sub(
        r"\.pdf$", "", original_name.strip(), flags=re.I
    ).lower()  # Drop the extension and lowercase
    cleaned = (
        re.sub(r"[^a-z0-9]+", "_", stem).strip("_") or "document"
    )  # Turn other characters into single underscores
    is_plain = re.fullmatch(
        r"[a-z0-9]+(-[a-z0-9]+)*", stem
    )  # Is it a simple hyphenated name?
    is_reserved = re.fullmatch(
        r"con|prn|aux|nul|com\d|lpt\d", cleaned
    )  # Is it a reserved Windows name?
    if not is_plain or is_reserved:  # Could it clash or be unusable?
        cleaned = f"{cleaned[:150]}_{hashlib.sha256(stem.encode()).hexdigest()[:8]}"  # Add a short hash to keep it unique
    return f"{cleaned}.pdf"  # Add the extension back


def is_valid_pdf(file_path: Path) -> bool:  # Checks that a file is a complete PDF
    if not file_path.is_file() or file_path.stat().st_size == 0:  # Missing or empty?
        return False  # Not valid
    with file_path.open("rb") as pdf_file:  # Open the file
        beginning = pdf_file.read(1024)  # Read the start
        pdf_file.seek(max(0, file_path.stat().st_size - 8192))  # Jump near the end
        ending = pdf_file.read()  # Read the end
    return b"%PDF-" in beginning and b"%%EOF" in ending  # Require both PDF markers


# ---------------------------------------------------------------------------
# Downloads
# ---------------------------------------------------------------------------
def fetch_in_browser(
    page: Page, url: str
) -> bytes:  # Downloads using the browser's session
    result = page.evaluate(  # Run JavaScript in the page
        """async ([url, timeout]) => {  // Receives the address and time limit
            const response = await fetch(url, {credentials: 'include', cache: 'no-store',  // Request the file with cookies
                                               signal: AbortSignal.timeout(timeout)});  // Stop if it takes too long
            const blob = await response.blob();  // Read the whole body
            const dataUrl = await new Promise((resolve, reject) => {  // Convert it to text
                const reader = new FileReader();  // Create a reader
                reader.onload = () => resolve(reader.result);  // Success
                reader.onerror = () => reject(reader.error);  // Failure
                reader.readAsDataURL(blob);  // Start reading
            });  // End of conversion
            return {status: response.status, type: response.headers.get('content-type') || '',  // Return status and type
                    data: dataUrl.slice(dataUrl.indexOf(',') + 1)};  // Return the data without its prefix
        }""",  # End of the JavaScript
        [url, DOWNLOAD_TIMEOUT_MS],  # Values passed to it
    )  # End of the call
    logger.debug(
        "HTTP %s, content type %s", result["status"], result["type"]
    )  # Record the response
    if result["status"] in (401, 403):  # Access refused?
        raise SessionExpiredError(f"HTTP {result['status']}")  # Log in again
    if result["status"] != 200:  # Any other bad status?
        raise RuntimeError(f"HTTP {result['status']}")  # Count as a failure
    content = base64.b64decode(result["data"])  # Decode the file
    if "text/html" in result["type"].lower() and re.search(
        rb"type=[\"']password", content, re.I
    ):  # Did we get a log-in page?
        raise SessionExpiredError("Received a log-in page")  # Log in again
    return content  # Give back the bytes


def download_pdf(
    page: Page, url: str, destination: Path
) -> bool:  # Saves one PDF safely
    partial_path = destination.with_name(
        destination.name + ".part"
    )  # Temporary filename
    for attempt in range(1, DOWNLOAD_ATTEMPTS + 1):  # Try several times
        try:  # Attempt the download
            logger.info(
                "Download start: %s (attempt %d/%d)",
                destination.name,
                attempt,
                DOWNLOAD_ATTEMPTS,
            )  # Record the start
            partial_path.write_bytes(
                fetch_in_browser(page, url)
            )  # Write to the temporary file
            if not is_valid_pdf(partial_path):  # Is it broken?
                raise RuntimeError("PDF validation failed")  # Reject it
            size = partial_path.stat().st_size  # Note the size
            os.replace(partial_path, destination)  # Move it into place
            logger.info(
                "Download complete and valid: %s (%d bytes)", destination.name, size
            )  # Record success
            return True  # Done
        except SessionExpiredError:  # Session ended
            raise  # Let the caller log in again
        except (PlaywrightError, RuntimeError, OSError) as error:  # Other failure
            logger.warning(
                "Attempt %d failed for %s: %s", attempt, destination.name, error
            )  # Record it
            if page.is_closed():  # Was the tab closed?
                raise PlaywrightError(
                    "The browser tab was closed"
                ) from error  # Restart the browser
            if attempt < DOWNLOAD_ATTEMPTS:  # More tries left?
                time.sleep(3 * attempt)  # Wait first
        finally:  # Always runs
            # Runs after success, failure and Ctrl+C, so no partial file is left behind
            partial_path.unlink(missing_ok=True)  # Remove any partial file
    logger.error("Download failed: %s (%s)", destination.name, url)  # All tries failed
    return False  # Report failure


def process_current_page(
    page: Page, statistics: Statistics
) -> None:  # Handles one results page
    hrefs = page.locator(PDF_LINK_SELECTOR).evaluate_all(
        "links => links.map(link => link.getAttribute('href'))"
    )  # Read every link address
    if not hrefs:  # None found?
        raise RuntimeError("No PDF links found on this page")  # Treat as a page error
    logger.info("Found %d PDF links.", len(hrefs))  # Record the count
    consecutive_failures = 0  # Reset the failure streak
    for href in dict.fromkeys(hrefs):  # Each link once
        url = urljoin(page.url, href)  # Make the address absolute
        query = {
            key.lower(): values for key, values in parse_qs(urlparse(url).query).items()
        }  # Read its parameters
        original_name = query.get("fname", [""])[0]  # Get the original filename
        if not original_name:  # Missing?
            logger.error("Link has no fname parameter: %s", url)  # Record it
            statistics.failed.add(url)  # Count as failed
            continue  # Next link
        file_name = sanitize_filename(original_name)  # Clean the name
        destination = PDF_FOLDER / file_name  # Full save path
        statistics.discovered.add(file_name)  # Count as found
        logger.debug(
            "%s -> %s | %s", original_name, file_name, url
        )  # Record the details

        if is_valid_pdf(destination):  # Already downloaded?
            logger.info("Already exists, skipping: %s", file_name)  # Say so
            if file_name not in statistics.downloaded:  # Not downloaded in this run?
                statistics.skipped.add(file_name)  # Count as skipped
            continue  # Never download it again
        if download_pdf(page, url, destination):  # Download it
            statistics.downloaded.add(file_name)  # Count success
            statistics.failed.discard(file_name)  # Clear any earlier failure
            consecutive_failures = 0  # Reset the streak
        else:  # It failed
            statistics.failed.add(file_name)  # Count it
            consecutive_failures += 1  # Extend the streak
            if (
                consecutive_failures >= FAILURES_BEFORE_SESSION_CHECK
            ):  # Too many in a row?
                raise SessionExpiredError(
                    "Many downloads failed in a row; checking the session"
                )  # Check the session
        time.sleep(SECONDS_BETWEEN_DOWNLOADS)  # Pause briefly


# ---------------------------------------------------------------------------
# Pagination
# ---------------------------------------------------------------------------
def read_page_position(page: Page) -> tuple[int, int]:  # Reads "Page X of Y"
    text = page.locator("#tbPager").first.evaluate(  # Read the pager
        """pager => {  // Work on the pager element
            const copy = pager.cloneNode(true);  // Copy it
            const originals = pager.querySelectorAll('input:not([type=image]):not([type=hidden]), select');  // Find number boxes and lists
            copy.querySelectorAll('input:not([type=image]):not([type=hidden]), select')  // Find the same ones in the copy
                .forEach((field, i) => field.replaceWith(' ' + originals[i].value + ' '));  // Replace them with their values
            return copy.textContent;  // Return the text
        }"""  # End of the JavaScript
    )  # End of the call
    match = re.search(r"Page\s*(\d+)\s*of\s*(\d+)", text, re.I)  # Find both numbers
    if not match:  # Not found?
        raise RuntimeError(f"Cannot read the pager text: {text!r}")  # Report it
    return int(match.group(1)), int(match.group(2))  # Give back current and total


def go_to_next_page(
    page: Page, current_page: int
) -> None:  # Clicks Next and waits for the new page
    logger.info(
        "Moving from page %d to page %d", current_page, current_page + 1
    )  # Record the move
    page.locator(
        NEXT_BUTTON_SELECTOR
    ).first.click()  # The click sends ViewState and EventValidation
    deadline = time.monotonic() + NAVIGATION_TIMEOUT_MS / 1000  # When to give up
    while time.monotonic() < deadline:  # Keep checking
        page.wait_for_timeout(500)  # Wait half a second
        try:  # The page may be reloading
            page.wait_for_load_state("domcontentloaded")  # Wait for the document
            if (
                read_page_position(page)[0] == current_page + 1
                and page.locator(PDF_LINK_SELECTOR).count()
            ):  # New number shown and links present?
                logger.info("Now on page %d", current_page + 1)  # Record success
                return  # Done
        except (PlaywrightError, RuntimeError) as error:  # Still changing
            logger.debug(
                "Postback still in progress: %s", error
            )  # Record and keep waiting
    raise RuntimeError(f"Page {current_page + 1} did not load")  # Gave up


def scrape_all_pages(
    context: BrowserContext, statistics: Statistics
) -> None:  # Walks all results pages
    page = open_pdf_listing(context)  # Open the list
    target_page = 1  # Start at page 1
    failures = 0  # No failures yet
    while True:  # Repeat until the last page
        try:  # Process one page
            current_page, total_pages = read_page_position(page)  # Where are we?
            statistics.total_pages = total_pages  # Remember the total
            if current_page > target_page:  # Further on than expected?
                raise RuntimeError(
                    "Listing is ahead of the expected page"
                )  # Start over
            # After a recovery the listing starts at page 1, so page forward again
            while current_page < target_page:  # Page forward to the target
                go_to_next_page(page, current_page)  # Click Next
                current_page += 1  # Count it
            logger.info(
                "=== Page %d of %d ===", current_page, total_pages
            )  # Record the page
            process_current_page(page, statistics)  # Download its files
            statistics.pages.add(current_page)  # Count the page
            failures = 0  # Reset failures
            if current_page >= total_pages:  # Last page?
                logger.info("Final page reached.")  # Say so
                statistics.completed = True  # Mark as complete
                return  # Done
            target_page = current_page + 1  # Set the next target
            go_to_next_page(page, current_page)  # Move on
        except (
            PlaywrightError,
            RuntimeError,
            SessionExpiredError,
        ) as error:  # Something went wrong
            failures += 1  # Count it
            logger.error(
                "Problem on page %d (%d/%d): %s",
                target_page,
                failures,
                PAGE_ATTEMPTS,
                error,
            )  # Record it
            if failures >= PAGE_ATTEMPTS:  # Too many?
                raise RuntimeError(
                    f"Stopped at page {target_page}. Run the script again to resume."
                ) from error  # Stop without skipping anything
            time.sleep(5 * failures)  # Wait first
            # Close extra QPD tabs, then open a fresh listing
            for tab in context.pages[1:]:  # Every extra tab
                tab.close()  # Is closed
            page = open_pdf_listing(context)  # Open the list again


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def print_summary(
    statistics: Statistics, started_at: float
) -> None:  # Prints the totals
    logger.info("========== SUMMARY ==========")  # Heading
    logger.info(
        "Finished all pages: %s", "yes" if statistics.completed else "NO"
    )  # Whether it finished
    logger.info(
        "Pages processed:    %d of %d", len(statistics.pages), statistics.total_pages
    )  # Pages
    logger.info("PDFs discovered:    %d", len(statistics.discovered))  # Found
    logger.info("PDFs downloaded:    %d", len(statistics.downloaded))  # Downloaded
    logger.info("PDFs skipped:       %d", len(statistics.skipped))  # Skipped
    logger.info("Download failures:  %d", len(statistics.failed))  # Failed
    for name in sorted(statistics.failed):  # Each failure
        logger.error("Failed: %s", name)  # Name it
    logger.info(
        "Execution time:     %.1f seconds", time.monotonic() - started_at
    )  # Run time


def main() -> int:  # Program entry point
    configure_logging()  # Set up logging
    started_at = time.monotonic()  # Start the timer
    statistics = Statistics()  # Create totals
    PDF_FOLDER.mkdir(exist_ok=True)  # Create the PDF folder
    for stale_file in PDF_FOLDER.glob("*.pdf.part"):  # Find leftover partial files
        stale_file.unlink()  # Delete them
    logger.info("Scraper starting. Saving to %s", PDF_FOLDER)  # Record the start

    try:  # Run the work
        for attempt in range(1, BROWSER_RESTARTS + 1):  # Allow browser restarts
            try:  # One browser session
                with sync_playwright() as playwright:  # Start Playwright
                    context = launch_browser(playwright)  # Open Chromium
                    try:  # Scrape
                        scrape_all_pages(context, statistics)  # Download everything
                    finally:  # Always
                        try:  # Try to
                            context.close()  # Close the browser
                        except PlaywrightError as error:  # It was already closed
                            logger.debug(
                                "Browser was already closed: %s", error
                            )  # Record it
                break  # Finished: no restart
            except PlaywrightError as error:  # The browser failed
                logger.error(
                    "Browser session %d failed: %s", attempt, error
                )  # Record it
                time.sleep(10)  # Wait before restarting
    except KeyboardInterrupt:  # Ctrl+C pressed
        logger.warning("Interrupted by user. Run again to resume.")  # Say how to resume
    except Exception:  # Unexpected error
        logger.exception("The scraper stopped because of an error.")  # Show the details
    finally:  # Always
        print_summary(statistics, started_at)  # Print totals
        logger.info("Scraper shut down.")  # Record the end
    return (
        0 if statistics.completed and not statistics.failed else 1
    )  # Exit code 0 means complete success


if __name__ == "__main__":  # Run only when started directly
    sys.exit(main())  # Start and return the exit code

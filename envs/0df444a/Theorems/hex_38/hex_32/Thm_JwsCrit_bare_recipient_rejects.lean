-- Prove2me | Theorems.hex_38.hex_32.Thm_JwsCrit_bare_recipient_rejects
-- name    : JwsCrit.bare_recipient_rejects
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:32:32.055372+00:00
-- url     : https://prove2.me/theorems/38321864-45ef-5cdb-ba99-a648b9c9271e
-- title:
--   A recipient with no extension support rejects every well-formed header with crit
-- statement:
--   For every well-formed header whose names include `crit`, the header is not processable by the empty list of supported names. Well-formedness is needed because it forces the "crit" list to be non-empty. Source: RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11): if any listed extension is not understood and supported then the JWS is invalid; producers MUST NOT use the empty list.
-- source:
--   RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11)

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- A recipient that supports no extension rejects every well-formed header that contains "crit". -/
theorem bare_recipient_rejects (h : Header) (hwf : wellFormed h) (hc : "crit" ∈ h.names) :
    ¬ processable [] h := by sorry

end JwsCrit

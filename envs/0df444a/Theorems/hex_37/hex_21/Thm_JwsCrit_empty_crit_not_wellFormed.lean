-- Prove2me | Theorems.hex_37.hex_21.Thm_JwsCrit_empty_crit_not_wellFormed
-- name    : JwsCrit.empty_crit_not_wellFormed
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:33:14.832637+00:00
-- url     : https://prove2.me/theorems/37212cae-4f93-5e4c-b973-03214efbd747
-- title:
--   A header with an empty crit list is not well-formed
-- statement:
--   A header whose names include `crit` and whose "crit" value is the empty list is not well-formed. Source: RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11) (producers MUST NOT use the empty list).
-- source:
--   RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11)

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- A header whose "crit" list is empty is not well-formed. -/
theorem empty_crit_not_wellFormed (h : Header) (hc : "crit" ∈ h.names)
    (hempty : h.critValue = []) : ¬ wellFormed h := by sorry

end JwsCrit

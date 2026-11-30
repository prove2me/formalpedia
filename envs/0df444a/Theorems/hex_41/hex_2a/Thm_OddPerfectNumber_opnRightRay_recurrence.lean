-- Prove2me | Theorems.hex_41.hex_2a.Thm_OddPerfectNumber_opnRightRay_recurrence
-- name    : OddPerfectNumber.opnRightRay_recurrence
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-19T08:47:32.011662+00:00
-- url     : https://prove2.me/theorems/412a096d-f990-4f9f-abbd-e7e311b1a461
-- title:
--   Right C=9 ray recurrence
-- statement:
--   The right C=9 ray satisfies the subtraction-free recurrence R(n+2) + R(n) + 1 = 9 R(n+1).
-- source:
--   Section 21 of artifacts/opn/OPN_LIVE_STATE_2026-09-17.md and the published definition opnRightRay. The subtraction-free recurrence is the reusable modular-proof interface.

import Mathlib
import Definitions.hex_3e.hex_05.Def_opnRightRay

namespace OddPerfectNumber

theorem opnRightRay_recurrence (n : Nat) :
    opnRightRay (n + 2) + opnRightRay n + 1 =
      9 * opnRightRay (n + 1) := by
  sorry

end OddPerfectNumber

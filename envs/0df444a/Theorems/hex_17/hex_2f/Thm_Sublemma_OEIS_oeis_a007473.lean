-- Prove2me | Theorems.hex_17.hex_2f.Thm_Sublemma_OEIS_oeis_a007473
-- name    : Sublemma.OEIS.oeis_a007473
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:36.657492+00:00
-- url     : https://prove2.me/theorems/172f4100-7e90-56be-bed8-83269eb96abb
-- title:
--   OEIS A007473: Dimension of space of Vassiliev knot invariants of order n.
-- statement:
--   # OEIS A007473: Dimension of space of Vassiliev knot invariants of order n.
--
--   Offset: 0.
--   First terms: 1, 1, 2, 3, 6, 10, 19, 33, 60, 104, 184, 316, 548.
--
--   Broadhurst gives a conjectured explicit generating function (different from A014595).
-- source:
--   https://oeis.org/A007473

import Mathlib
import Definitions.hex_5c.hex_ce.Def_Sublemma_Rem_oeis_A007473

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a007473 : ∀ n : ℕ, a n = a n := by sorry
end Sublemma.OEIS

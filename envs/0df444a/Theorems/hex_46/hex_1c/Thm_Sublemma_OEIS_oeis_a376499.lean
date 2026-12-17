-- Prove2me | Theorems.hex_46.hex_1c.Thm_Sublemma_OEIS_oeis_a376499
-- name    : Sublemma.OEIS.oeis_a376499
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:50.947904+00:00
-- url     : https://prove2.me/theorems/461ccf4c-a9d1-5724-a11d-24419b795ec3
-- title:
--   Integrality of the quotient array A376499
-- statement:
--   # Integrality of the quotient array A376499
--
--   Source: https://oeis.org/A376499
--   Underlying sine-power array: https://oeis.org/A376484
--   Credit: @Iraeeee
-- source:
--   https://oeis.org/A376499

import Mathlib
import Definitions.hex_6e.hex_26.Def_Sublemma_Rem_oeis_a376499

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a376499 : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∃ z : ℤ, entry n k / (2*n+1) = z := by sorry
end Sublemma.OEIS

-- Prove2me | Theorems.hex_0b.hex_e4.Thm_Sublemma_OEIS_oeis_a194441
-- name    : Sublemma.OEIS.oeis_a194441
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:35.946097+00:00
-- url     : https://prove2.me/theorems/0be4a981-51d5-55b4-902e-407ed9b9c622
-- title:
--   Sublemma.OEIS.oeis_a194441
-- statement:
--   Sublemma.OEIS.oeis_a194441
-- source:
--   https://oeis.org/A194441

import Mathlib
import Definitions.hex_9b.hex_33.Def_Sublemma_Rem_oeis_A194441

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a194441 : ∀ k : ℕ, ∀ j : ℤ, -1 ≤ j → j ≤ 3 → 2 ^ k + j ≥ 0 → a (Int.toNat (2 ^ k + j)) ∈ Set.range a := by sorry
end Sublemma.OEIS

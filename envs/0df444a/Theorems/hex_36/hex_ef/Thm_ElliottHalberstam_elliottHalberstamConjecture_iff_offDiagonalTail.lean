-- Prove2me | Theorems.hex_36.hex_ef.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff_offDiagonalTail
-- name    : ElliottHalberstam.elliottHalberstamConjecture_iff_offDiagonalTail
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:20.509769+00:00
-- url     : https://prove2.me/theorems/36efcdf5-69e7-588b-8c36-58be9a1d9c61
-- title:
--   EH is equivalent to off-diagonal character tail estimates
-- statement:
--   **Stage 8.** All remaining cancellation is between distinct characters.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterOffDiagonal.lean#L121-L135

import Mathlib
import Definitions.hex_d4.hex_7c.Def_EH_CharacterOffDiagonal

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.elliottHalberstamConjecture_iff_offDiagonalTail {σ : ℝ} (hσ : σ < 1 / 2) :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A → OffDiagonalTail σ θ A := by sorry

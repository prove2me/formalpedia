-- Prove2me | Theorems.hex_39.hex_20.Thm_ElliottHalberstam_primitiveEnergy_block
-- name    : ElliottHalberstam.primitiveEnergy_block
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:14.314945+00:00
-- url     : https://prove2.me/theorems/39208791-a956-5b9e-8de3-d2ec6ccde004
-- title:
--   On a dyadic block trade the sieve weight d/φ(d) for 1/φ(d)
-- statement:
--   On a dyadic block trade the sieve weight d/φ(d) for 1/φ(d).
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterDiagonal.lean#L75-L106

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveEnergy_block {x : ℝ} (hx : 2 < x) {R M Q : ℕ}
    (hR : 1 ≤ R) (hRM : R ≤ M) (hMQ : M ≤ Q) :
    ∑ d ∈ Ioc M (2 * M), (d.totient : ℝ)⁻¹ * primitiveEnergy x d ≤
      (8 * x / R + 20 * Q) * (x * Real.log x ^ 2) := by sorry

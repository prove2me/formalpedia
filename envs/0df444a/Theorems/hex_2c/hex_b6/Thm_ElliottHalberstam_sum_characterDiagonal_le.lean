-- Prove2me | Theorems.hex_2c.hex_b6.Thm_ElliottHalberstam_sum_characterDiagonal_le
-- name    : ElliottHalberstam.sum_characterDiagonal_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:03.576082+00:00
-- url     : https://prove2.me/theorems/2cb67e6b-159a-54b0-bd8d-a65054703e02
-- title:
--   Count each primitive inducer once at each multiple of its conductor
-- statement:
--   Count each primitive inducer once at each multiple of its conductor.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterDiagonal.lean#L143-L177

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_characterDiagonal_le (x : ℝ) (D Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ * characterDiagonal x D q ≤
      (∑ k ∈ Icc 1 Q, (k.totient : ℝ)⁻¹) *
        ∑ d ∈ Ioc (max 1 D) Q, (d.totient : ℝ)⁻¹ * primitiveEnergy x d := by sorry

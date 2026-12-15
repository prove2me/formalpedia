-- Prove2me | Theorems.hex_20.hex_c7.Thm_ElliottHalberstam_exceptionalWeight_mul_le_card
-- name    : ElliottHalberstam.exceptionalWeight_mul_le_card
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:03.741557+00:00
-- url     : https://prove2.me/theorems/20c7a9ab-cdb0-5725-8718-89df0dfd4c9d
-- title:
--   Exceptional weight is bounded by a cardinality count
-- statement:
--   A cardinality test for the exceptional weight. Every exceptional modulus exceeds x^σ, so its reciprocal totient is at most 3 log x / x^σ.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Level05005.lean#L116-L135

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.exceptionalWeight_mul_le_card {σ θ : ℝ} (hθ : θ ≤ 1) (A : ℝ) {x : ℕ} (hx : 2 < x) :
    exceptionalWeight σ θ A x * (x : ℝ) ^ σ ≤
      ((exceptionalModuli σ θ A x).card : ℝ) * (3 * Real.log x) := by sorry

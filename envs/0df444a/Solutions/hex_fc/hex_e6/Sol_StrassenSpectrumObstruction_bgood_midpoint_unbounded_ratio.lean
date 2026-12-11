-- Prove2me | solution 1 for StrassenSpectrumObstruction.bgood_midpoint_unbounded_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:46:17.286797+00:00
-- url     : https://prove2.me/submissions/d4ed15dd-d66b-42f7-a844-0668b1c33ac6

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution (r K : Nat) (hr : 1 ≤ r) :
    ((2 * r + 1 : Int) ^ 2 - 8 * (r : Int) = (2 * r - 1 : Int) ^ 2) ∧
    (8 * (r : Int) < (2 * r + 1 : Int) ^ 2) ∧
    (2 * K * K ≤ r → (K : Int) ^ 2 * (8 * (r : Int)) < (2 * r + 1 : Int) ^ 2) := by
  have hr' : (1 : Int) ≤ r := by exact_mod_cast hr
  refine ⟨by grind, ?_, ?_⟩
  · have : 0 < ((2 * r - 1 : Int)) ^ 2 := by
      have h : 0 < (2 * r - 1 : Int) := by omega
      rw [show ((2 * r - 1 : Int)) ^ 2 = (2 * r - 1) * (2 * r - 1) by grind]
      exact Int.mul_pos h h
    grind
  · intro h
    have h' : (2 * (K : Int) * K) ≤ r := by exact_mod_cast h
    have h2 : (K : Int) ^ 2 * (8 * r) ≤ 4 * r * r := by
      have : (K : Int) ^ 2 * 2 ≤ r := by grind
      have := Int.mul_le_mul_of_nonneg_right this (show (0:Int) ≤ 4 * r by omega)
      grind
    grind

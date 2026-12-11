-- Prove2me | solution 2 for StrassenSpectrumObstruction.bgood_midpoint_unbounded_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:46:47.325693+00:00
-- url     : https://prove2.me/submissions/7d2628d0-2c88-46d1-bb73-ed5fe52a207f

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_97.hex_3c.Thm_StrassenSpectrumObstruction_mul_reassoc4

open StrassenSpectrumObstruction

theorem solution (r K : Nat) (hr : 1 ≤ r) :
    ((2 * r + 1 : Int) ^ 2 - 8 * (r : Int) = (2 * r - 1 : Int) ^ 2) ∧
    (8 * (r : Int) < (2 * r + 1 : Int) ^ 2) ∧
    (2 * K * K ≤ r → (K : Int) ^ 2 * (8 * (r : Int)) < (2 * r + 1 : Int) ^ 2) := by
  have h2r2 : (2 * (r : Int)) * (2 * (r : Int)) = 4 * ((r : Int) * (r : Int)) := by rw [mul_reassoc4]; rfl
  have hL : (2 * (r : Int) + 1) ^ 2 = 4 * ((r : Int) * (r : Int)) + 4 * (r : Int) + 1 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, h2r2]; omega
  have hR : (2 * (r : Int) - 1) ^ 2 = 4 * ((r : Int) * (r : Int)) - 4 * (r : Int) + 1 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, h2r2]; omega
  have hid : (2 * (r : Int) + 1) ^ 2 - 8 * (r : Int) = (2 * (r : Int) - 1) ^ 2 := by rw [hL, hR]; omega
  have hpos : 0 < (2 * (r : Int) - 1) ^ 2 := by
    have h1 : 1 ≤ 2 * (r : Int) - 1 := by omega
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact Int.lt_of_lt_of_le (by omega) (Int.mul_le_mul h1 h1 (by omega) (by omega))
  refine ⟨hid, by omega, fun hK => ?_⟩
  have hKZ : 2 * ((K : Int) * (K : Int)) ≤ (r : Int) := by
    have h := Int.ofNat_le.mpr hK
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc] at h
    exact h
  have hKsq' : (K : Int) ^ 2 * (8 * (r : Int)) = (2 * ((K : Int) * (K : Int))) * (4 * (r : Int)) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have h1 : ((K : Int) * (K : Int)) * (8 * (r : Int)) = ((K : Int) * (K : Int)) * (2 * (4 * (r : Int))) := by
      have : (8 : Int) * (r : Int) = 2 * (4 * (r : Int)) := by omega
      rw [this]
    rw [h1, ← Int.mul_assoc, Int.mul_comm ((K : Int) * (K : Int)) 2]
  rw [hKsq', hL]
  have hmul : (2 * ((K : Int) * (K : Int))) * (4 * (r : Int)) ≤ (r : Int) * (4 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_right hKZ (by omega)
  have hr4 : (r : Int) * (4 * (r : Int)) = 4 * ((r : Int) * (r : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm (r : Int) 4, Int.mul_assoc]
  omega

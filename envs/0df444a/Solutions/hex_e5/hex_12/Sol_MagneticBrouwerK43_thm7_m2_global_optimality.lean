-- Prove2me | solution 1 for MagneticBrouwerK43.thm7_m2_global_optimality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:21:08.679601+00:00
-- url     : https://prove2.me/submissions/9ea40921-6a45-4c68-99a7-19694fb4978c

import Theorems.hex_05.hex_d2.Thm_MagneticBrouwerK43_sq_nonneg_int

open MagneticBrouwerK43

theorem solution (m : Int) :
    (27 * (m * m * m * m) - 16 * ((2 * m - 1) * (2 * m - 1) * (2 * m - 1)) =
      ((m - 2) * (m - 2)) * (27 * (m * m) - 20 * m + 4)) ∧
    (0 ≤ 27 * (m * m * m * m) - 16 * ((2 * m - 1) * (2 * m - 1) * (2 * m - 1))) := by
  have hfac : 27 * (m * m * m * m) - 16 * ((2 * m - 1) * (2 * m - 1) * (2 * m - 1)) =
      ((m - 2) * (m - 2)) * (27 * (m * m) - 20 * m + 4) := by
    have hcb : (2 * m - 1) * (2 * m - 1) * (2 * m - 1) =
        8 * (m * (m * m)) - 12 * (m * m) + 6 * m - 1 := by
      have hsq : (2 * m - 1) * (2 * m - 1) = 4 * (m * m) - 4 * m + 1 := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
        have : m * (2 * m) = 2 * (m * m) := Int.mul_left_comm m 2 m
        omega
      rw [hsq]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul, Int.mul_assoc]
      have e1 : m * (m * (2 * m)) = 2 * (m * (m * m)) := by
        rw [Int.mul_left_comm m 2, Int.mul_left_comm m 2]
      have e2 : m * (2 * m) = 2 * (m * m) := Int.mul_left_comm m 2 m
      omega
    have hsq2 : (m - 2) * (m - 2) = m * m - 4 * m + 4 := by
      simp only [Int.sub_mul, Int.mul_sub]; have : m * 2 = 2 * m := Int.mul_comm m 2; omega
    rw [hcb, hsq2]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
    have e1 : m * (m * (27 * (m * m))) = 27 * (m * (m * (m * m))) := by
      rw [Int.mul_left_comm m 27, Int.mul_left_comm m 27]
    have e2 : m * (m * (20 * m)) = 20 * (m * (m * m)) := by
      rw [Int.mul_left_comm m 20, Int.mul_left_comm m 20]
    have e3 : m * (m * 4) = 4 * (m * m) := by
      rw [Int.mul_comm m 4, Int.mul_left_comm m 4]
    have e4 : m * (27 * (m * m)) = 27 * (m * (m * m)) := Int.mul_left_comm m 27 _
    have e5 : m * (20 * m) = 20 * (m * m) := Int.mul_left_comm m 20 m
    have e6 : m * 4 = 4 * m := Int.mul_comm m 4
    omega
  have hnn : 0 ≤ 27 * (m * m * m * m) - 16 * ((2 * m - 1) * (2 * m - 1) * (2 * m - 1)) := by
    rw [hfac]
    have hquad : 0 ≤ 27 * (m * m) - 20 * m + 4 := by
      have h27 : 27 * (27 * (m * m) - 20 * m + 4) = (27 * m - 10) * (27 * m - 10) + 8 := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
        have e1 : m * (27 * m) = 27 * (m * m) := Int.mul_left_comm m 27 m
        have e2 : m * 10 = 10 * m := Int.mul_comm m 10
        omega
      have s2 := sq_nonneg_int (27 * m - 10)
      omega
    exact Int.mul_nonneg (sq_nonneg_int (m - 2)) hquad
  exact ⟨hfac, hnn⟩

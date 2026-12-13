-- Prove2me | solution 2 for SchurMultiplierRicci.rhombus_60_exact_3_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:58.376932+00:00
-- url     : https://prove2.me/submissions/4fde1813-f406-4f43-a40c-040c34bca760

import Mathlib
theorem solution :
    (10 : Int) + 2 = 4 * 3 ∧
    10 * 2 = 20 ∧
    (10 : Int) * 3 = 30 ∧
    (3 : Int) * 10 = 30 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop

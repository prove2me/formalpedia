-- Prove2me | solution 3 for QuantumEnzymeCatalysis.T28_golden_ratio_peak_and_widening
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:40.28857+00:00
-- url     : https://prove2.me/submissions/39142da0-9021-4823-b136-4572183f140f

import Mathlib
theorem solution :
    ((1236 * 1236 + 2 * 1236 * 1000 - 4 * 1000000 : Int) < 0) ∧
    ((1237 * 1237 + 2 * 1237 * 1000 - 4 * 1000000 : Int) > 0) ∧
    (100000 * 100000 * 5 > 223606 * 223606) ∧ (3606 * 3 > 10000) := by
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

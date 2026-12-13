-- Prove2me | solution 2 for YM229.exact_rational_projector_and_soft_vs_hard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:05.175426+00:00
-- url     : https://prove2.me/submissions/ca84b6fe-1ecb-49c5-9c49-149e06e374d5

import Mathlib
theorem solution :
    (1 * 4 + 8 * 1 = 12) ∧
    (12 * 1 = 3 * 4) ∧
    (2 * 32 = 64) ∧
    (64 < 85) ∧
    (97 * 1 = 97) := by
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

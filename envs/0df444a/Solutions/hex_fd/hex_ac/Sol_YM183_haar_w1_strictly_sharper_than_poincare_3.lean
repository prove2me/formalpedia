-- Prove2me | solution 3 for YM183.haar_w1_strictly_sharper_than_poincare
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:12.675643+00:00
-- url     : https://prove2.me/submissions/05718198-eae3-4d6e-b3a5-a347f4657604

import Mathlib
theorem solution :
    12 * 8 * 8 * (10000 * 10000) < 81 * (31415 * 31415) ∧
    16 * 8 = 128 ∧
    (9 * 31415) * 1000 > 128 * 220886 := by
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

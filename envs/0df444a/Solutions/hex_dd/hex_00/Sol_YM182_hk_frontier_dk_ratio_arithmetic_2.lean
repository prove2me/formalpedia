-- Prove2me | solution 2 for YM182.hk_frontier_dk_ratio_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:05.577126+00:00
-- url     : https://prove2.me/submissions/1b03efd0-c47c-48c5-9ce5-28719a6645a9

import Mathlib
theorem solution :
    (1361 * 101322 < 1380 * 100000) ∧
    (12569 * 109 < 1380 * 1000) ∧
    (14380 * 959 < 1380 * 10000) := by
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

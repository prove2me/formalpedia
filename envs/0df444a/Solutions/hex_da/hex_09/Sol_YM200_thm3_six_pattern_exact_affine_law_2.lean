-- Prove2me | solution 2 for YM200.thm3_six_pattern_exact_affine_law
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:40.413708+00:00
-- url     : https://prove2.me/submissions/ddecfda5-0af3-4c3e-a653-ea89f7866d41

import Mathlib
theorem solution :
    (96 + 48 + 192 + 384 = 24 * 30) /\
    (384 + 48 + 96 + 96 = 96 + 24 * 22) /\
    (160 + 16 = 96 + 48 + 32) /\
    (24 * 30 = 24 * 22 + 24 * 8) /\
    (48 + 16 = 64) /\
    (64 * 3 = 24 * 8) := by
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

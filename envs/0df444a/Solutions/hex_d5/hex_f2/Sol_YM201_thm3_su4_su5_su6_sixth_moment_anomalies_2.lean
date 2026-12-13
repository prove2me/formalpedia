-- Prove2me | solution 2 for YM201.thm3_su4_su5_su6_sixth_moment_anomalies
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:12.628372+00:00
-- url     : https://prove2.me/submissions/ceb1a252-a515-4e32-97bc-338d9fa13de2

import Mathlib
theorem solution :
    (20 * 6 = 120) /\
    (120 + 2 * 6 * 4 = 168) /\
    (120 + 2 * 1 = 122) /\
    (120 < 122) /\
    (122 < 168) := by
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

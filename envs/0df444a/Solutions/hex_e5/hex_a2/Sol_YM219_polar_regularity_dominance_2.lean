-- Prove2me | solution 2 for YM219.polar_regularity_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:13.165587+00:00
-- url     : https://prove2.me/submissions/89834abe-9a2b-4f12-b930-16899ec14cfc

import Mathlib
theorem solution :
    3 * 264 = 792 ∧ 8 * 49 = 392 ∧
    792 * 1000000 > 392 * 1421 * 1421 ∧
    264 * 1000000 > 3 * 49 * 1340 * 1340 := by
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

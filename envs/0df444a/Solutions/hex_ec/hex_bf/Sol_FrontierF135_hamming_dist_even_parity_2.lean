-- Prove2me | solution 2 for FrontierF135.hamming_dist_even_parity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:55.843514+00:00
-- url     : https://prove2.me/submissions/91a7127c-bca9-4b2c-9f72-5112bb4cbed6

import Mathlib
theorem solution (wu wv dotuv : Int) (hu : wu % 2 = 0) (hv : wv % 2 = 0) :
    (wu + wv - 2 * dotuv) % 2 = 0 := by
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

-- Prove2me | solution 3 for MitoPolaritonChannelCapacityCert.cert_c12_1mbps_het_compression
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:49.607278+00:00
-- url     : https://prove2.me/submissions/a7e5cf7e-bc32-4c26-a1ff-768002f7438e

import Mathlib
theorem solution :
    306 * 32610 < 100 * 100000 /\
    100 * 100000 < 307 * 32609 /\
    307 < 400 := by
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

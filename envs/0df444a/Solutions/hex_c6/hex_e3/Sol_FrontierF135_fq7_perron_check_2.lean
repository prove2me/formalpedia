-- Prove2me | solution 2 for FrontierF135.fq7_perron_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:10:30.004481+00:00
-- url     : https://prove2.me/submissions/9bae7ff3-ae5e-4cb1-bb5c-30f85feafc7a

import Mathlib
theorem solution :
    154 ∣ 3080 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | positivity | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | positivity | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop

-- Prove2me | solution 2 for OV80.krawtchouk_inversion_up_to_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:28.142172+00:00
-- url     : https://prove2.me/submissions/2cd6ebba-fba1-48a4-8b20-11fee0e6ea48

import Mathlib
import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80
theorem solution : checkKrawtchoukInversionRange 12 = true := by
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

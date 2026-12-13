-- Prove2me | solution 2 for FiniteTempPolyakovCerts.table3_anisotropic_be_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:26.711107+00:00
-- url     : https://prove2.me/submissions/b83682b0-ff8d-480e-b854-a084f1f88890

import Mathlib
import Definitions.hex_de.hex_94.Def_FiniteTempPolyakovCerts_8BEV94

open FiniteTempPolyakovCerts
theorem solution : check_table3_anisotropic_be = true := by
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

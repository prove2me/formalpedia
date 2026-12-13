-- Prove2me | solution 2 for PlaquetteAsymCerts.thm_table2_2d_su2_algebraic_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:13.876739+00:00
-- url     : https://prove2.me/submissions/fe24cdb1-324a-479e-ac64-462b53b20747

import Mathlib
import Definitions.hex_99.hex_0e.Def_PlaquetteAsymCerts_93WSCW

open PlaquetteAsymCerts
theorem solution : checkTable2 = true := by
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

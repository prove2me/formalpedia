-- Prove2me | solution 2 for LuscherWeiszMultilevelCerts.table3_be4d_slab_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:08.004308+00:00
-- url     : https://prove2.me/submissions/1ade8180-567c-4f63-98f1-e5164ae11660

import Mathlib
import Definitions.hex_06.hex_22.Def_LuscherWeiszMultilevelCerts_8JA8WZ

open LuscherWeiszMultilevelCerts
theorem solution : checkTable3 = true := by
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

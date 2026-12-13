-- Prove2me | solution 2 for StoutSmearedQcdCerts.all_stout_smeared_qcd_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:04.205742+00:00
-- url     : https://prove2.me/submissions/c91a86e5-0442-4483-914d-fcaf07afb808

import Mathlib
import Definitions.hex_92.hex_2c.Def_StoutSmearedQcdCerts_84KR0J

open StoutSmearedQcdCerts
theorem solution :
    check_4d_diffeo_stout = true ∧
    check_single_plaquette_stout = true ∧
    check_4d_bakry_emery_stout = true ∧
    check_stout_combinatorics = true := by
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

-- Prove2me | solution 2 for Airr_8YNV8T.ym81_total_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:49.061737+00:00
-- url     : https://prove2.me/submissions/114b44ef-c9b3-4716-97f9-e3a1e646de3f

import Mathlib
import Definitions.hex_d2.hex_c7.Def_PolyakovSuscCerts_8YNV8T

open Airr_8YNV8T
theorem solution : totalCertCount = 26 := by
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

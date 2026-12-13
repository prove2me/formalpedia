-- Prove2me | solution 2 for MitoCristaeConfinementCert.fabry_perot_crista_cutoff_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:37.569493+00:00
-- url     : https://prove2.me/submissions/2347ad7c-3ec9-49b6-96bc-e54ac76153c2

import Mathlib
import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert
theorem solution :
    3445 * 87000 < 299792458 /\
    299792458 < 3446 * 87000 /\
    1188 * 29 * 8700 < 299792458 /\
    39 * 30 < 1188 /\
    29 * 40 < 1188 := by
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

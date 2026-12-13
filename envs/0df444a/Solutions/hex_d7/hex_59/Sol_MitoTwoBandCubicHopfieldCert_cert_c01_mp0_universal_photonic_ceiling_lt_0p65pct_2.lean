-- Prove2me | solution 2 for MitoTwoBandCubicHopfieldCert.cert_c01_mp0_universal_photonic_ceiling_lt_0p65pct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:29.588567+00:00
-- url     : https://prove2.me/submissions/488b7e0f-b1ca-4a01-aee9-7b5484b83080

import Mathlib
import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert
theorem solution :
    let A1 : Int := 4 * 865 * 854 * (110 * 110)
    let A2 : Int := 4 * 865 * 875 * (140 * 140)
    let D2 : Int := 875 * 875 - 854 * 854
    A1 < A2 /\
    10000 * (D2 * D2) < 65 * (D2 * D2 + 4 * A1 + A2) := by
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

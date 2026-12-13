-- Prove2me | solution 2 for MitoTwoBandCubicHopfieldCert.cert_c01_canonical_ch2_usc_brackets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:24.276789+00:00
-- url     : https://prove2.me/submissions/f6aab06d-de94-43ab-be6d-5e368f8ffa98

import Mathlib
import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert
theorem solution :
    Q3_factored (705 * 705) 865 854 875 110 140 < 0 /\
    0 < Q3_factored (706 * 706) 865 854 875 110 140 /\
    0 < Q3_factored (862 * 862) 865 854 875 110 140 /\
    Q3_factored (863 * 863) 865 854 875 110 140 < 0 /\
    Q3_factored (1062 * 1062) 865 854 875 110 140 < 0 /\
    0 < Q3_factored (1063 * 1063) 865 854 875 110 140 := by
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

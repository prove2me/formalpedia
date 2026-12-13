-- Prove2me | solution 3 for SpatialStringTensionCerts.fuss_catalan_3d_4d_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:53.835517+00:00
-- url     : https://prove2.me/submissions/3aba362d-cac7-4100-b828-673ab7588748

import Mathlib
import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts
theorem solution :
    (9 ^ 9) * 10 < 231 * (8 ^ 8) ∧
    (8 * (9 ^ 3)) * 100 < 143 * (8 ^ 4) ∧
    (15 ^ 15) * 100 < 3941 * (14 ^ 14) ∧
    (12 * (15 ^ 5)) * 100 < 122 * (14 ^ 6) := by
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

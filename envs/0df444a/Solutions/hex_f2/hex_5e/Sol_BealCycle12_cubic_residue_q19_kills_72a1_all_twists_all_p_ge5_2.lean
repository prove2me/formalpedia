-- Prove2me | solution 2 for BealCycle12.cubic_residue_q19_kills_72a1_all_twists_all_p_ge5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:27.966604+00:00
-- url     : https://prove2.me/submissions/b2c263d0-ea51-490b-881f-532e7d05377e

import Mathlib
import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12
theorem solution :
    checkCubicFrobeniusGapQ19Nat = true := by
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

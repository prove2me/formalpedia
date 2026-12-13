-- Prove2me | solution 2 for Width3Beyond3Tenths.thm21_universal_r_chain_r2_at_03045
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:38.385844+00:00
-- url     : https://prove2.me/submissions/5ae6f53a-013a-4ba0-8637-9ea083ec49e2

import Mathlib
import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths
theorem solution :
    let d : Int := 3045; let S : Int := 10000
    5 * d * d + 5 * d * S < 2 * S * S := by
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

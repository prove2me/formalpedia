-- Prove2me | solution 2 for WoodallTropicalFarkas.universal_chain_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:18.367034+00:00
-- url     : https://prove2.me/submissions/532ba260-a669-48e7-acd6-2bec8ebdc22b

import Mathlib
import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas
theorem solution (phi rho : Int) :
    (6 * phi >= 6 - 2 * rho -> rho <= 5 -> phi >= 0) /\
    (8 * phi >= 8 - 6 * rho -> rho <= 1 -> phi >= 1) /\
    (10 * phi >= 10 - 12 * rho -> rho = 3 -> 10 * phi >= -26) := by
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

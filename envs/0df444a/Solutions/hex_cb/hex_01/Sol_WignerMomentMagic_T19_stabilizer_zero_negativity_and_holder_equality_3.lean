-- Prove2me | solution 3 for WignerMomentMagic.T19_stabilizer_zero_negativity_and_holder_equality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:30.166775+00:00
-- url     : https://prove2.me/submissions/95e533d5-d667-4c66-8754-42aefb307cbe

import Mathlib
import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic
theorem solution :
    sumRaw stab_d3 = 3 ∧
    sumNeg stab_d3 = 0 ∧
    sumPow 2 stab_d3 * sumPow 2 stab_d3 = sumPow 1 stab_d3 * sumPow 3 stab_d3 ∧
    sumPow 4 stab_d3 * sumPow 4 stab_d3 = sumPow 2 stab_d3 * sumPow 6 stab_d3 := by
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

-- Prove2me | solution 2 for StabilizerChromaticChasm.rm24_spectral_moments
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:49.386602+00:00
-- url     : https://prove2.me/submissions/4e38c13b-cf6a-4f4f-b499-cba9cdf93aee

import Mathlib
import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm
theorem solution :
    (1 + 35 + 840 + 120 + 28 : Int) = 1024 ∧
    (1 * 435 + 35 * 51 + 840 * 3 + 120 * (-29) + 28 * (-45) : Int) = 0 ∧
    (1 * 435 * 435 + 35 * 51 * 51 + 840 * 3 * 3 + 120 * (-29) * (-29) + 28 * (-45) * (-45) : Int)
      = 1024 * 435 := by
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

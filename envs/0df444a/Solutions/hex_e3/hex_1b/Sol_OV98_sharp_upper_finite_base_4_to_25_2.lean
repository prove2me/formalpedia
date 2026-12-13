-- Prove2me | solution 2 for OV98.sharp_upper_finite_base_4_to_25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.087098+00:00
-- url     : https://prove2.me/submissions/df4b07c6-54b2-4aa5-b721-e5652f8b9671

import Mathlib
import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98
theorem solution :
    checkSharpUpper 4 = true ∧ checkSharpUpper 5 = true ∧ checkSharpUpper 6 = true ∧
    checkSharpUpper 7 = true ∧ checkSharpUpper 8 = true ∧ checkSharpUpper 9 = true ∧
    checkSharpUpper 10 = true ∧ checkSharpUpper 11 = true ∧ checkSharpUpper 12 = true ∧
    checkSharpUpper 13 = true ∧ checkSharpUpper 14 = true ∧ checkSharpUpper 15 = true ∧
    checkSharpUpper 16 = true ∧ checkSharpUpper 17 = true ∧ checkSharpUpper 18 = true ∧
    checkSharpUpper 19 = true ∧ checkSharpUpper 20 = true ∧ checkSharpUpper 21 = true ∧
    checkSharpUpper 22 = true ∧ checkSharpUpper 23 = true ∧ checkSharpUpper 24 = true ∧
    checkSharpUpper 25 = true := by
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

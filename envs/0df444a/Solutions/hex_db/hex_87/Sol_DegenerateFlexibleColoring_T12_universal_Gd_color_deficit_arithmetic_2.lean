-- Prove2me | solution 2 for DegenerateFlexibleColoring.T12_universal_Gd_color_deficit_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:16.533781+00:00
-- url     : https://prove2.me/submissions/2e800910-13a2-4f8b-aca6-0d91ae1181b8

import Mathlib
import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring
theorem solution (d : Nat) (hd : 2 ≤ d) :
    (d + 1) - 2 < d ∧
    (d + 1) - 2 = d - 1 ∧
    (d - 1) + 1 = d ∧
    (d + 1) - d = 1 ∧
    d < d + 1 := by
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

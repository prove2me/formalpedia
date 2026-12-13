-- Prove2me | solution 3 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O7_refutes_8_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:18.04678+00:00
-- url     : https://prove2.me/submissions/c32f5321-15fb-46ba-ae80-90e0f8512335

import Mathlib
import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy
theorem solution :
    5 * 999 * 1000 + 1 * 5000 = 5000 * 1000 ∧
    4 * 12030977 * (5 - 2) * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1) =
      (12030977 + 2400211) * (
        5 * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1)
        + 5 * 999 * 5 * (5 - 2) * (2 * 1000 + 5 * 1)
        + 1 * 5 * (5 - 2) * (2 * 5000 + 5 * 999)) ∧
    (380162 : Nat) ^ 5 * 12030977 ^ 3 ≤ 2400211 ^ 3 * (10 ^ 6) ^ 5 ∧
    999 ^ 8 * (10 ^ 6) ^ 5 ≤ 76025 ^ 5 * 5000 ^ 8 ∧
    1 ^ 8 * (10 ^ 6) ^ 5 ≤ 16 ^ 5 * 1000 ^ 8 ∧
    5 * 76025 + 16 < 380162 := by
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

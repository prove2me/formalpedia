-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm10_petz_weights_positivity_interval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:54.763479+00:00
-- url     : https://prove2.me/submissions/d03b14d4-3a1b-4426-80e7-a8b43c85a1aa

import Mathlib
import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi
theorem solution (p q : Int)
    (hlo : -q ≤ 2 * p) (hhi : 2 * p ≤ 0) :
    q - 2 * p ≥ q ∧ q + 2 * p ≥ 0 ∧ (2 * p = -q → q + 2 * p = 0) := by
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

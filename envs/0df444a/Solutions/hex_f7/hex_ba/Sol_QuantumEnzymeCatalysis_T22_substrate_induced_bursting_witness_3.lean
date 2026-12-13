-- Prove2me | solution 3 for QuantumEnzymeCatalysis.T22_substrate_induced_bursting_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.404173+00:00
-- url     : https://prove2.me/submissions/76f2458b-d6fe-4b48-810c-e373f6e2ffc9

import Mathlib
theorem solution :
    (149 < 169) ∧ (13 * 13 = 169) ∧ (169 - 20 = 149) ∧
    ((6 * (1 * 3 + (1 - 2) * 4) + 1 * (1 + 1 + 4) : Int) = 0) ∧
    (21313 > 21025) ∧ (145 * 145 = 21025) ∧ (21025 + 288 = 21313) := by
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

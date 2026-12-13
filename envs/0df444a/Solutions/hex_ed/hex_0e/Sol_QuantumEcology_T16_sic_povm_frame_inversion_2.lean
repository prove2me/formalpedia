-- Prove2me | solution 2 for QuantumEcology.T16_sic_povm_frame_inversion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.37541+00:00
-- url     : https://prove2.me/submissions/e3b1d6ee-21ac-4180-a1db-ce4d0fdb88c8

import Mathlib
theorem solution (x1 x2 x3 x4 : Int) :
    let X  := x1 + x2 + x3 + x4
    let Px := x1 + x2 - x3 - x4
    let Py := x1 - x2 + x3 - x4
    let Pz := x1 - x2 - x3 + x4
    (X + Px + Py + Pz = 4 * x1) ∧
    (X + Px - Py - Pz = 4 * x2) ∧
    (X - Px + Py - Pz = 4 * x3) ∧
    (X - Px - Py + Pz = 4 * x4) := by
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

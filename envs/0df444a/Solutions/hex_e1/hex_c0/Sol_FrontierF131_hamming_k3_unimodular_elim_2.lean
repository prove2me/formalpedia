-- Prove2me | solution 2 for FrontierF131.hamming_k3_unimodular_elim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.329728+00:00
-- url     : https://prove2.me/submissions/a0b1493b-9318-4cac-9ba3-ae872ca218a9

import Mathlib
theorem solution :
    let d1 := (1 : Int); let d2 := (1 : Int)
    let b11 := (-2 : Int); let b12 := (-1 : Int)
    let b21 := (-1 : Int); let b22 := (-2 : Int)
    let row0_c1 := d1 - d2
    let row0_c2 := d2
    let row1_c1 := -(b11 - b12)
    let row1_c0 := -(d1 + (b11 - b12))
    let row2_c0 := (d1 + d2) + 0
    let row2_c2 := (b12 + b22) - (b11 + b21) * 0
    row0_c1 = 0 ∧ row0_c2 = 1 ∧ row1_c1 = 1 ∧ row1_c0 = 0 ∧ row2_c0 = 2 ∧ row2_c2 = -3 := by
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

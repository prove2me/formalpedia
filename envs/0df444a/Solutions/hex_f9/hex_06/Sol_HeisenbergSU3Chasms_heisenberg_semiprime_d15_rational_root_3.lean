-- Prove2me | solution 3 for HeisenbergSU3Chasms.heisenberg_semiprime_d15_rational_root
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:27.317064+00:00
-- url     : https://prove2.me/submissions/355d8a4b-bb82-43c5-a0fb-a4b80ea3eea1

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution :
    let p : Rat := 3
    let q : Rat := 5
    let disc : Rat := 4*p*p*q*q + 4*p*p*q + 4*p*q*q + p*p + q*q - 46*p*q + 24*p + 24*q - 16
    let lam : Rat := -35 / 2
    disc = 30 * 30 ∧
    (-4 * lam * lam - 4 * lam * p * q + 4 * lam * p + 4 * lam * q + 8 * lam +
     3 * p * p * q * q + 6 * p * p * q + 6 * p * q * q - 44 * p * q + 20 * p + 20 * q - 20) = 0 := by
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

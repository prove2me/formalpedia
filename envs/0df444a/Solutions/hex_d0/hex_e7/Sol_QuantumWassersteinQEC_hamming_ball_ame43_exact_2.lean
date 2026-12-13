-- Prove2me | solution 2 for QuantumWassersteinQEC.hamming_ball_ame43_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:38.992628+00:00
-- url     : https://prove2.me/submissions/bf898dec-68c6-4501-80c6-d1413a5f3a81

import Mathlib
import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt
theorem solution :
    let d4 : Nat := 3 ^ 4
    let b0 : Nat := 1
    let b1 : Nat := 1 + 4 * (3 ^ 2 - 1)
    let b2 : Nat := 1 + 4 * (3 ^ 2 - 1) + 6 * (3 ^ 2 - 1) ^ 2
    b0 = 1 ∧ b1 = 33 ∧ d4 ≤ b2 ∧ (d4 - b0) + (d4 - b1) = 128 ∧ d4 = 81 := by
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

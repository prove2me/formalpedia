-- Prove2me | solution 3 for QuantumBiologicalClocks.T29_n3_asymmetric_tridiag_beats_79_tenths
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.916643+00:00
-- url     : https://prove2.me/submissions/e8b67af3-265e-4cda-b66c-2a9429fc28a5

import Mathlib
theorem solution :
    let u : Int := 21
    let v : Int := 36
    let s : Int := 100
    let s2 := s * s
    let s4 := s2 * s2
    let u2 := u * u
    let u4 := u2 * u2
    let v2 := v * v
    let v4 := v2 * v2
    let num_base := 4 * u4 + u2 * s2 + 2 * v4
    let num := num_base * num_base
    let den := 16 * u4 * u4 + 32 * u4 * u2 * v2 + 8 * u4 * u2 * s2
             - 16 * u4 * v4 - 8 * u4 * v2 * s2 + u4 * s4
             + 8 * u2 * v4 * v2 - 2 * u2 * v4 * s2 + 4 * v4 * v4
    10 * num > 79 * den ∧ den > 0 := by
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

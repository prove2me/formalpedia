-- Prove2me | solution 2 for YM173Core.thm41_conditioned_jensen_wang_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.239155+00:00
-- url     : https://prove2.me/submissions/b56a5717-814d-4a0b-b3d2-f9f13aa41cbc

import Mathlib
theorem solution :
    -- At m=7, a=1/2 ((1-a)^2 = 1/4):
    -- V_2 = 1/100 => mu = 4/100 = 1/25, mu_G = 1 - 7/25 = 18/25 > 0
    Nat.beq (25 - 7) 18 = true ∧
    Nat.blt 0 18 = true ∧
    -- V_2 = 1/1000 => mu = 4/1000 = 1/250, mu_G = 1 - 7/250 = 243/250 > 0
    Nat.beq (250 - 7) 243 = true ∧
    -- SU(6) Ricci curvature K_6 = 6/2 = 3 and worst-case diameter numerator 6^2 / 4 = 9
    Nat.beq (6 / 2) 3 = true ∧
    Nat.beq ((6 * 6) / 4) 9 = true ∧
    -- Pairwise L^4 interpolation exponent sum: 1/4 + 3/4 = 1 (1 + 3 = 4)
    Nat.beq (1 + 3) 4 = true := by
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

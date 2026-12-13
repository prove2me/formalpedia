-- Prove2me | solution 3 for QuantumThermomajorization.benchmark_qutrit_half_quarter_quarter_dual_gaps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.421276+00:00
-- url     : https://prove2.me/submissions/a65a0427-31f5-4174-8986-4f0e6eccadb4

import Mathlib
theorem solution :
    -- g = (2/4, 1/4, 1/4): ETO gap 2*(1/4)*(1/4)/(1/2)^2 = 1/2:
    (2 * 1 * 1 * 2 = 1 * 2 * 2) ∧
    -- M = 1/2 >= A(1/2, 1/4) = 3/8: 4 >= 3
    (3 ≤ 4) ∧
    -- (sqrt(g_1*g_2)/(2*g_1))^2 = (1/8) / 1 = 1/8; (sqrt(g_2*g_3)/(2*g_1))^2 = 1/16:
    (1 * 16 = 2 * 8) := by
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

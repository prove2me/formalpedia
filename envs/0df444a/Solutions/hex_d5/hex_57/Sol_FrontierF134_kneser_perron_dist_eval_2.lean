-- Prove2me | solution 2 for FrontierF134.kneser_perron_dist_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:06.653994+00:00
-- url     : https://prove2.me/submissions/c64d00fc-4c17-4eb2-ab3a-fd051ee8c5c7

import Mathlib
theorem solution (n N : Nat) (hN : 2 * N = n * (n - 1)) (hn : 2 ≤ n) :
    2 * (N + 2 * (n - 1) - 3) = n * (n - 1) + 4 * n - 10 := by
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

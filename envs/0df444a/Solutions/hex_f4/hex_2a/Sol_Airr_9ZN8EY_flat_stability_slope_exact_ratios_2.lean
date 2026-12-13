-- Prove2me | solution 2 for Airr_9ZN8EY.flat_stability_slope_exact_ratios
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.116821+00:00
-- url     : https://prove2.me/submissions/816a6ffb-a41f-4054-b886-40fe96731ca9

import Mathlib
theorem solution :
    -- Exact flat-background stability linear slope B = k_pl * N_p * L * (L - 1):
    -- Z4 raw: 1 * 6 * 4 * 3 = 72
    -- D4 raw: 1 * 8 * 3 * 2 = 48  (ratio 72/48 = 3/2)
    -- D4 continuum (k_pl = 1/2): 4 * 3 * 2 = 24  (ratio 72/24 = 3)
    -- Exact Zeeman degree k_pl * N_p * (L - 1):
    -- Z4 raw: 6 * 3 = 18; D4 raw: 8 * 2 = 16 (< 18); D4 cont: 4 * 2 = 8 (< 18)
    (6 * 4 * 3 = 72) ∧ (8 * 3 * 2 = 48) ∧ (4 * 3 * 2 = 24) ∧
    (48 * 3 = 72 * 2) ∧ (24 * 3 = 72) ∧ (8 * 2 < 6 * 3) ∧ (4 * 2 < 6 * 3) := by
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

-- Prove2me | solution 2 for KPathBorderedSporadicCore.thm4_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.441296+00:00
-- url     : https://prove2.me/submissions/192116cc-a25f-431f-a586-e0fd5a8ced0e

import Mathlib
theorem solution :
    -- Even-k bordered Schur numerators k*t*(h*t+1) / (2*(t*k+1)) at k=2,4,6, t=1,2,3
    (2 * 1 * (1 * 1 + 1) = 4 ∧ 2 * 2 * (1 * 2 + 1) = 12 ∧ 2 * 3 * (1 * 3 + 1) = 24) ∧
    (4 * 1 * (3 * 1 + 1) = 16 ∧ 4 * 2 * (3 * 2 + 1) = 56 ∧ 4 * 3 * (3 * 3 + 1) = 120) ∧
    (6 * 1 * (5 * 1 + 1) = 36 ∧ 6 * 2 * (5 * 2 + 1) = 132 ∧ 6 * 3 * (5 * 3 + 1) = 288) ∧
    -- Exact sporadic-nullity indices across Branches 1a/1b, 2, and 3
    ((3 - 1) * 6 = 12 ∧ (3 - 1) * 6 - 2 = 10) ∧
    ((5 - 1) * 10 = 40 ∧ (5 - 1) * 10 - 2 = 38) ∧
    ((3 - 1) * 18 = 36 ∧ (9 - 1) * 18 = 144) ∧
    ((3 - 1) * (8 - 4) + 2 = 10 ∧ (5 - 1) * (16 - 4) + 2 = 50 ∧ (7 - 1) * (24 - 4) + 2 = 122) ∧
    -- Tightness indices r = P_k - 2h + 1 = (k - 2)*h + 1 for k = 4, 6, 8, 10
    (2 * 3 + 1 = 7 ∧ 4 * 5 + 1 = 21 ∧ 6 * 7 + 1 = 43 ∧ 8 * 9 + 1 = 73) := by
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

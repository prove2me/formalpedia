-- Prove2me | solution 2 for Airr_84YTFB.thm41_allN_contraction_and_dk_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:47.09499+00:00
-- url     : https://prove2.me/submissions/bb480888-0dee-4afe-a5f8-f364c80d2ad4

import Mathlib
theorem solution :
    (∀ L1 L2 C : Nat, L1 ≤ L2 → 2 * (L1 + C) ≤ 2 * (L2 + C)) ∧
    (44040 < 100000 ∧ 5140 < 100000 ∧ 1866 < 100000 ∧ 31693 < 100000 ∧
     93797 < 100000 ∧ 93395 < 100000 ∧ 98605 < 100000) ∧
    (98 * 10166 < 1000000 ∧ 1000000 < 99 * 10166) := by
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

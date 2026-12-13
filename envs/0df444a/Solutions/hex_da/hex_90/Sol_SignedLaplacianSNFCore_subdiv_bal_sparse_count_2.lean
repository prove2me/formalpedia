-- Prove2me | solution 2 for SignedLaplacianSNFCore.subdiv_bal_sparse_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:10.221256+00:00
-- url     : https://prove2.me/submissions/3b76d165-f4e5-49f2-aff4-31934d9ff38c

import Mathlib
theorem solution (n m k : Nat) (hn : 1 <= n)
    (hmn : n - 1 <= m) (hm2 : m + 2 <= 2 * n) :
    (k - 1) * m + (2 * n - 2 - m) + (m + 1 - n) + 1 = n + (k - 1) * m := by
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

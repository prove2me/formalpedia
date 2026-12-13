-- Prove2me | solution 3 for JoinMultipartiteSNFCore.multipartite_caseB_even_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:06.431325+00:00
-- url     : https://prove2.me/submissions/cac706af-5d8f-4c37-bafa-752a75394ab0

import Mathlib
theorem solution (N k r1 s : Nat)
    (hk : k = r1 + s) (hs : s ≥ 2) (hN : N ≥ r1 + 2 * s) :
    (k - 1) + (N - 2 * s - r1 + 2) + (s - 2) + 1 = N := by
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

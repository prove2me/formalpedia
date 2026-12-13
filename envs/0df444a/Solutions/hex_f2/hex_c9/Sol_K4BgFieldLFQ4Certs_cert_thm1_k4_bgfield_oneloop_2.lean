-- Prove2me | solution 2 for K4BgFieldLFQ4Certs.cert_thm1_k4_bgfield_oneloop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:29.603063+00:00
-- url     : https://prove2.me/submissions/b2b4af12-6f4b-4fba-b503-1a5e9e8842fa

import Mathlib
theorem solution :
    (9 + 4 = 13) ∧
    (8 + 3 = 11) ∧
    (61 + 5 = 66) ∧
    (2 * 33 = 66) ∧
    (97 + 18 = 115) ∧
    (5 * 23 = 115) ∧
    (3 * 2 * 6 = 2 * 18) := by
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

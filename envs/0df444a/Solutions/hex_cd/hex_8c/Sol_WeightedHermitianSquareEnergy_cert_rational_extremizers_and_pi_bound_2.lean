-- Prove2me | solution 2 for WeightedHermitianSquareEnergy.cert_rational_extremizers_and_pi_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.031592+00:00
-- url     : https://prove2.me/submissions/679e21e7-ac15-4ce9-9146-9d974967a3cf

import Mathlib
theorem solution :
    -- m = 2 (n = 17, d = 16, b* = 2/5): s^- = 32/5 = 2*16/(4+1)
    (2 ^ 4 + 1 = 17 ∧ 2 * 16 = 32 ∧ 2 ^ 2 + 1 = 5 ∧ 4 * 25 + 15 * 4 = 32 * 5) ∧
    -- m = 3 (n = 82, d = 81, b* = 3/10): s^- = 162/10 = 81/5 = 2*81/(9+1)
    (3 ^ 4 + 1 = 82 ∧ 2 * 81 = 162 ∧ 3 ^ 2 + 1 = 10 ∧ 9 * 100 + 80 * 9 = 162 * 10) ∧
    -- m = 4 (n = 257, d = 256, b* = 4/17): s^- = 512/17 = 2*256/(16+1)
    (4 ^ 4 + 1 = 257 ∧ 2 * 256 = 512 ∧ 4 ^ 2 + 1 = 17 ∧ 16 * 289 + 255 * 16 = 512 * 17) ∧
    -- m = 5 (n = 626, d = 625, b* = 5/26): s^- = 1250/26 = 625/13
    (5 ^ 4 + 1 = 626 ∧ 2 * 625 = 1250 ∧ 5 ^ 2 + 1 = 26 ∧ 25 * 676 + 624 * 25 = 1250 * 26) ∧
    -- (22/7)^2 / 2 = 242/49 < 5  <=>  242 < 245
    (22 ^ 2 = 2 * 242 ∧ 242 < 5 * 49) := by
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

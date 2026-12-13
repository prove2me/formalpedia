-- Prove2me | solution 2 for UniversalHermitianLaplacianEnergy.cert_n4_three_tier_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.589294+00:00
-- url     : https://prove2.me/submissions/d12b69d7-40cf-4021-95a5-1433b9b7132f

import Mathlib
theorem solution :
    -- 6 < 2 + 2 sqrt(5) <=> 4 < 2 sqrt(5) <=> 16 < 20
    (16 < 20) ∧
    -- 2 + 2 sqrt(5) < 4 sqrt(3) <=> 1 + sqrt(5) < 2 sqrt(3) <=> 6 + 2 sqrt(5) < 12 <=> 2 sqrt(5) < 6 <=> 20 < 36
    (20 < 36) ∧
    -- 5-decimal window for 2 + 2 sqrt(5) ~ 6.47214: (4472135)^2 < 20 * (10^6)^2 < (4472145)^2
    ((4472135 : Nat) ^ 2 < 20 * 1000000 ^ 2 ∧ 20 * 1000000 ^ 2 < (4472145 : Nat) ^ 2) ∧
    -- 5-decimal window for 4 sqrt(3) ~ 6.92820: (6928195)^2 < 48 * (10^6)^2 < (6928205)^2
    ((6928195 : Nat) ^ 2 < 48 * 1000000 ^ 2 ∧ 48 * 1000000 ^ 2 < (6928205 : Nat) ^ 2) := by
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

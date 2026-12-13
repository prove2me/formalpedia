-- Prove2me | solution 2 for QuantumFrustration.thm7_finite_strict_separation_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:57.329025+00:00
-- url     : https://prove2.me/submissions/6edff479-357a-4fce-9db1-c2a74018aaed

import Mathlib
import Definitions.hex_4a.hex_fc.Def_QuantumFrustrationCore_9S9R8C

open QuantumFrustration QuantumFrustration.ZEis QuantumFrustration.ZCyc8
theorem solution :
    -- K_{3,3}: 1 < 3 - sqrt(3)  <=>  sqrt(3) < 2  <=>  3 < 4
    (3 < 4) ∧
    -- K_4 - e: 3 - sqrt(5) < 1  <=>  2 < sqrt(5)  <=>  4 < 5
    (4 < 5) ∧
    -- K_5 - e: (9 - sqrt(33))/2 < 2  <=>  5 < sqrt(33)  <=>  25 < 33
    (25 < 33) ∧
    -- K_{2,2,2}: 2 < 4 - sqrt(2)  <=>  sqrt(2) < 2  <=>  2 < 4
    (2 < 4) ∧
    -- Prism: 1 < (5 - sqrt(5))/2  <=>  sqrt(5) < 3  <=>  5 < 9
    (5 < 9) := by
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

-- Prove2me | solution 2 for F136SymmetricDesignLeviCore.levi_global_snf_div_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:50.476907+00:00
-- url     : https://prove2.me/submissions/ad6df0a9-4b1b-4fba-a998-403d44a4b862

import Mathlib
theorem solution (k lam v : Int) :
    ((1 : Int) ∣ lam) ∧ (lam ∣ lam * v) ∧ (lam * v ∣ k * (lam * v)) := by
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

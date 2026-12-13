-- Prove2me | solution 3 for AirrF39SrgSedentariness.cocktail_rational_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:39.768302+00:00
-- url     : https://prove2.me/submissions/2e613ed3-9d6c-45c1-a442-bb5fb6dacaa2

import Mathlib
import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness
theorem solution (a b p q : Nat) (hab : a ≤ b) (hle : 10 * p ≤ q) :
    (3600 * b + 1800 * a ≥ 1800 * b + 2578 * a) ∧
    (400 * q ≥ 560 * p + 344 * q) ∧
    (500 * (157 * 2940000 - 3869893) > 111 * 2058000000 ∧ 42 * 111 * 111 > 2 * 500 * 500) := by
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

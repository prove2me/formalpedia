-- Prove2me | solution 2 for UnconditionalPebbling.prop_4_3_split_budget_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:59.018437+00:00
-- url     : https://prove2.me/submissions/5e715cc6-59bf-4d2f-9c71-394a9b7eb90a

import Mathlib
import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling
theorem solution (b c_h c_h' tot s_K s_I : Nat)
    (htot : 3 * b + 1 ≤ tot) (hsI : s_I ≤ b) (hlt : s_K < s_I)
    (hacc : 2 * c_h' = tot + c_h - s_K - s_I) :
    (s_I - s_K) + 1 ≤ c_h' := by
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

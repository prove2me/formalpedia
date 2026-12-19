-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr_plus_two_projects_one_minus_half_log_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:21:40.651729+00:00
-- url     : https://prove2.me/submissions/08dc0f10-9f92-4a23-9a0a-cb9a99572eab

import Theorems.hex_1e.hex_18.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_log_threshold_condition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (1 - Real.log 2 / 2)) 2 Pstar := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  refine theorem_3_equal_split_ejr_plus_k_log_threshold_condition I v B_G hBG pre Pstar α αE π b
    hgreedy hequal hprofile hmin hmes 2 (by norm_num) (1 - Real.log 2 / 2) (by linarith)
    (by linarith) ?_
  intro u hu hku
  push_cast
  set a : ℝ := 1 - Real.log 2 / 2 - (2 - 1) * u with ha
  by_cases hh : a ≤ 1 / 2
  · exact Or.inl hh
  · right
    push_neg at hh
    have h2a : 0 < 2 * a := by linarith
    have hlog : 1 - (2 * a)⁻¹ ≤ Real.log (2 * a) := Real.one_sub_inv_le_log_of_pos h2a
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog
    have hinv : a * (2 * a)⁻¹ = 1 / 2 := by field_simp
    have key : a * (1 - (2 * a)⁻¹) ≤ a * (Real.log 2 + Real.log a) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    rw [mul_sub, mul_one, hinv, mul_add] at key
    have hu' : u = 1 - Real.log 2 / 2 - a := by rw [ha]; ring
    rw [hu']
    nlinarith [mul_le_mul_of_nonneg_left hl2'.le (show (0:ℝ) ≤ a - 1/2 by linarith)]

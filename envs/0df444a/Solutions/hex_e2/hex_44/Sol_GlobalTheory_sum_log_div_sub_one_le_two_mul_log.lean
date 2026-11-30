-- Prove2me | solution 1 for GlobalTheory.sum_log_div_sub_one_le_two_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:46:44.048358+00:00
-- url     : https://prove2.me/submissions/d3b4cb6c-bf93-4543-aea6-e8e695db8920

import Mathlib
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Theorems.hex_75.hex_75.Thm_GlobalTheory_sub_one_le_two_mul_sub_one_mul_factorization_factorial
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_factorial_succ_le_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {B : ℕ} (hB : 2 ≤ B) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ B) :
    ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) ≤ 2 * Real.log B := by
  have hB1 : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have h1 : ∑ p ∈ S, ((B.factorial.factorization p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (B.factorial : ℕ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors]
      exact ⟨(hS p hp).1, ((hS p hp).1.dvd_factorial).2 (hS p hp).2, B.factorial_ne_zero⟩
    · intro p _ _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have h2 : Real.log (B.factorial : ℕ) ≤ ((B : ℝ) - 1) * Real.log B := by
    obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
    have h := factorial_succ_le_pow n
    have h' : (((n + 1).factorial : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast h
    have := Real.log_le_log (by exact_mod_cast (n + 1).factorial_pos) h'
    rw [Real.log_pow] at this
    convert this using 2
    push_cast; ring
  have h3 : ((B : ℝ) - 1) * ∑ p ∈ S, Real.log p / ((p : ℝ) - 1)
      ≤ 2 * ∑ p ∈ S, ((B.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
    have h := sub_one_le_two_mul_sub_one_mul_factorization_factorial (hS p hp).1 (hS p hp).2
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg _
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h hl]
  refine le_of_mul_le_mul_left ?_ hB1
  nlinarith
end GlobalTheory

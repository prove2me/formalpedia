-- Prove2me | solution 1 for StabExtentRank.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:46:38.41811+00:00
-- url     : https://prove2.me/submissions/b9728d9d-a136-4551-b2b1-8a689f5463aa

import Mathlib
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms
import Theorems.hex_e0.hex_1b.Thm_StabExtentRank_corollary_4_9

open Matrix StabilizerRank

namespace StabExtentRank

theorem _root_.solution :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ A : Op n, cliffRank A ≤ k →
      lamC A ^ 2 ≤ (2 : ℝ) ^ (c * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) *
        ((2 : ℝ) ^ n)⁻¹ * frobSq A := by
  refine ⟨24, by norm_num, ?_⟩
  intro n _ k hk A hA
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog : Real.logb 2 (2 * (k : ℝ)) ≤ 2 * Real.logb 2 ((k : ℝ) + 1) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity :
      0 < 2 * (k : ℝ)) (show 2 * (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 by nlinarith [sq_nonneg (k : ℝ)])
    rwa [Real.logb_pow, Nat.cast_ofNat] at h
  have hb : 0 ≤ (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) :=
    mul_nonneg hk0.le (Real.logb_nonneg (by norm_num) (by linarith))
  have hsqrt : Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) ≤
      2 * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1)) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hprod := mul_le_mul_of_nonneg_left hlog hk0.le
    nlinarith [Real.sq_sqrt hb]
  have hbound : boundB k ≤
      (2 : ℝ) ^ (24 * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) := by
    rw [boundB, if_neg (by omega)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hf : 0 ≤ frobSq A := by unfold frobSq; positivity
  exact (corollary_4_9 n k A hA).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound (by positivity)) hf)

end StabExtentRank

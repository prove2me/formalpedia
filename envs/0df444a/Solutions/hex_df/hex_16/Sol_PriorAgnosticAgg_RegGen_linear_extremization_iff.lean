-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_linear_extremization_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:18:26.097801+00:00
-- url     : https://prove2.me/submissions/bbdefd2c-facb-47be-8475-c19b062836b8

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_2f.hex_d1.Thm_PriorAgnosticAgg_RegGen_average_profile_criterion
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

namespace LinExt

lemma clip_sq_le (S : ℝ) : (min 1 (max 0 S)) ^ 2 ≤ S ^ 2 := by
  rcases le_total S 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]; nlinarith [sq_nonneg S]
  · rw [max_eq_right h]
    rcases le_total S 1 with h1 | h1
    · rw [min_eq_right h1]
    · rw [min_eq_left h1]; nlinarith

lemma one_sub_clip_sq_le (S : ℝ) : (1 - min 1 (max 0 S)) ^ 2 ≤ (1 - S) ^ 2 := by
  rcases le_total S 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]; nlinarith
  · rw [max_eq_right h]
    rcases le_total S 1 with h1 | h1
    · rw [min_eq_right h1]
    · rw [min_eq_left h1]; nlinarith [sq_nonneg (1 - S)]

end LinExt

/-- **Clipped linear extremization of the average.** For a slope `s ≥ 0`, the aggregator
`f(x₁,x₂) = min 1 (max 0 (1/2 + s((x₁+x₂)/2 - 1/2)))` is general-minimax if and only if
`s ≤ 2`. -/
theorem RegGen_linear_extremization_iff_aux :
    ∀ s : ℝ, 0 ≤ s →
      (RegGen.{u} (fun x₁ x₂ => min 1 (max 0 (1 / 2 + s * ((x₁ + x₂) / 2 - 1 / 2))))
        = ((1 / 4 : ℝ) : EReal) ↔ s ≤ 2) := by
  intro s hs
  constructor
  · intro h
    by_contra hc
    push Not at hc
    -- diagonal witness x = 1/2 + 1/(4s): no clipping, deviation (s-1)/(4s) > 1/(4s)
    set ε := 1 / (4 * s) with hε
    have hε0 : 0 < ε := by rw [hε]; positivity
    have hεs : s * ε = 1 / 4 := by rw [hε]; field_simp
    have hε1 : ε < 1 / 8 := by rw [hε, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hd := (RegGen_ge_diag.{u} (fun x₁ x₂ => min 1 (max 0 (1 / 2 + s * ((x₁ + x₂) / 2 - 1 / 2))))
      (1 / 2 + ε) ⟨by linarith, by linarith⟩).2
    have e : min 1 (max 0 (1 / 2 + s * ((1 / 2 + ε + (1 / 2 + ε)) / 2 - 1 / 2))) = 3 / 4 := by
      rw [show 1 / 2 + s * ((1 / 2 + ε + (1 / 2 + ε)) / 2 - 1 / 2) = 3 / 4 by linarith]
      norm_num
    have hlt : ((1 / 4 : ℝ) : EReal) <
        (((min 1 (max 0 (1 / 2 + s * ((1 / 2 + ε + (1 / 2 + ε)) / 2 - 1 / 2))) - (1 / 2 + ε)) ^ 2
          + (1 / 2 + ε) * (1 - (1 / 2 + ε)) : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff, e]
      have : ε < 1 / 4 - ε := by
        have : 2 * ε < 1 / 4 := by
          have h2 : 2 * s * ε < s * (1 / 4) := by nlinarith
          nlinarith
        linarith
      nlinarith
    have := lt_of_lt_of_le hlt hd
    rw [h] at this
    exact lt_irrefl _ this
  · intro hs2
    apply RegGen_average_profile_criterion.{u}
      (fun A => min 1 (max 0 (1 / 2 + s * (A - 1 / 2)))) s (by fun_prop) hs hs2
    intro A _
    refine ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _, ?_, ?_⟩
    · have := LinExt.clip_sq_le (1 / 2 + s * (A - 1 / 2))
      have h2 : s ^ 2 * (A - 1 / 2) ^ 2 ≤ 2 * s * (A - 1 / 2) ^ 2 := by
        have : s ^ 2 ≤ 2 * s := by nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      nlinarith
    · have := LinExt.one_sub_clip_sq_le (1 / 2 + s * (A - 1 / 2))
      have h2 : s ^ 2 * (A - 1 / 2) ^ 2 ≤ 2 * s * (A - 1 / 2) ^ 2 := by
        have : s ^ 2 ≤ 2 * s := by nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      nlinarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ∀ s : ℝ, 0 ≤ s →
      (RegGen.{u} (fun x₁ x₂ => min 1 (max 0 (1 / 2 + s * ((x₁ + x₂) / 2 - 1 / 2))))
        = ((1 / 4 : ℝ) : EReal) ↔ s ≤ 2) :=
  RegGen_linear_extremization_iff_aux.{u}

-- Prove2me | solution 1 for PriorAgnosticAgg.table5_profiles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:22:57.996175+00:00
-- url     : https://prove2.me/submissions/d8c98587-cd8e-43f3-9266-81d4536c4c1e

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

lemma wavg_eq' (a b θ₁ θ₂ v : ℝ) (h : a + b ≠ 0) (h' : a * θ₁ + b * θ₂ = v * (a + b)) :
    wavg a b θ₁ θ₂ = v := by
  unfold wavg; rw [div_eq_iff h]; linarith

/-- Eqn. (10) and the omniscient forecasts in the proof of Theorem 5.1 (Table 5 structures, `r = √5`;
signal `true` is `s_H`). For each structure: the probabilities of the profiles `(s_L,s_L)`, `(s_H,s_H)`,
`(s_L,s_H)` and the omniscient forecast on each. -/
theorem table5_profiles :
    let r := Real.sqrt 5
    (1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) false + (3 - r) / 2 * lik (1) false * lik (1) false = (1 + r) / 8 ∧
    wavg ((1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) false) ((3 - r) / 2 * lik (1) false * lik (1) false) ((3 - r) / 4) (1) = (3 - r) / 4 ∧
    (1 - (3 - r) / 2) * lik ((3 - r) / 4) true * lik ((3 - r) / 4) true + (3 - r) / 2 * lik (1) true * lik (1) true = (1 + r) / 8 ∧
    wavg ((1 - (3 - r) / 2) * lik ((3 - r) / 4) true * lik ((3 - r) / 4) true) ((3 - r) / 2 * lik (1) true * lik (1) true) ((3 - r) / 4) (1) = (15 - 5 * r) / 4 ∧
    (1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) true + (3 - r) / 2 * lik (1) false * lik (1) true = (3 - r) / 8 ∧
    wavg ((1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) true) ((3 - r) / 2 * lik (1) false * lik (1) true) ((3 - r) / 4) (1) = (3 - r) / 4 ∧
    (1 - (r - 1) / 2) * lik (0) false * lik (0) false + (r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) false = (1 + r) / 8 ∧
    wavg ((1 - (r - 1) / 2) * lik (0) false * lik (0) false) ((r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) false) (0) ((1 + r) / 4) = (5 * r - 11) / 4 ∧
    (1 - (r - 1) / 2) * lik (0) true * lik (0) true + (r - 1) / 2 * lik ((1 + r) / 4) true * lik ((1 + r) / 4) true = (1 + r) / 8 ∧
    wavg ((1 - (r - 1) / 2) * lik (0) true * lik (0) true) ((r - 1) / 2 * lik ((1 + r) / 4) true * lik ((1 + r) / 4) true) (0) ((1 + r) / 4) = (1 + r) / 4 ∧
    (1 - (r - 1) / 2) * lik (0) false * lik (0) true + (r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) true = (3 - r) / 8 ∧
    wavg ((1 - (r - 1) / 2) * lik (0) false * lik (0) true) ((r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) true) (0) ((1 + r) / 4) = (1 + r) / 4 := by
  intro r
  have h5 : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < r := by nlinarith [Real.sqrt_nonneg 5]
  have h3 : r < 3 := by nlinarith [Real.sqrt_nonneg 5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (r/32 + 1/32) * h5
  · apply wavg_eq'
    · have hd : (1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) false + (3 - r) / 2 * lik (1) false * lik (1) false = (1 + r) / 8 := by
        simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (r/32 + 1/32) * h5
      rw [hd]; apply ne_of_gt; linarith
    · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (0) * h5
  · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (r/32 - 7/32) * h5
  · apply wavg_eq'
    · have hd : (1 - (3 - r) / 2) * lik ((3 - r) / 4) true * lik ((3 - r) / 4) true + (3 - r) / 2 * lik (1) true * lik (1) true = (1 + r) / 8 := by
        simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (r/32 - 7/32) * h5
      rw [hd]; apply ne_of_gt; linarith
    · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (r^2/32 - 5*r/16 + 21/32) * h5
  · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (3/32 - r/32) * h5
  · apply wavg_eq'
    · have hd : (1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) true + (3 - r) / 2 * lik (1) false * lik (1) true = (3 - r) / 8 := by
        simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (3/32 - r/32) * h5
      rw [hd]; apply ne_of_gt; linarith
    · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (0) * h5
  · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (r/32 - 7/32) * h5
  · apply wavg_eq'
    · have hd : (1 - (r - 1) / 2) * lik (0) false * lik (0) false + (r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) false = (1 + r) / 8 := by
        simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (r/32 - 7/32) * h5
      rw [hd]; apply ne_of_gt; linarith
    · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (-r^2/32 + 5*r/16 - 21/32) * h5
  · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (r/32 + 1/32) * h5
  · apply wavg_eq'
    · have hd : (1 - (r - 1) / 2) * lik (0) true * lik (0) true + (r - 1) / 2 * lik ((1 + r) / 4) true * lik ((1 + r) / 4) true = (1 + r) / 8 := by
        simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (r/32 + 1/32) * h5
      rw [hd]; apply ne_of_gt; linarith
    · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (0) * h5
  · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (3/32 - r/32) * h5
  · apply wavg_eq'
    · have hd : (1 - (r - 1) / 2) * lik (0) false * lik (0) true + (r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) true = (3 - r) / 8 := by
        simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (3/32 - r/32) * h5
      rw [hd]; apply ne_of_gt; linarith
    · simp only [lik, if_true, Bool.false_eq_true, if_false]; linear_combination (0) * h5

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    let r := Real.sqrt 5
    (1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) false + (3 - r) / 2 * lik (1) false * lik (1) false = (1 + r) / 8 ∧
    wavg ((1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) false) ((3 - r) / 2 * lik (1) false * lik (1) false) ((3 - r) / 4) (1) = (3 - r) / 4 ∧
    (1 - (3 - r) / 2) * lik ((3 - r) / 4) true * lik ((3 - r) / 4) true + (3 - r) / 2 * lik (1) true * lik (1) true = (1 + r) / 8 ∧
    wavg ((1 - (3 - r) / 2) * lik ((3 - r) / 4) true * lik ((3 - r) / 4) true) ((3 - r) / 2 * lik (1) true * lik (1) true) ((3 - r) / 4) (1) = (15 - 5 * r) / 4 ∧
    (1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) true + (3 - r) / 2 * lik (1) false * lik (1) true = (3 - r) / 8 ∧
    wavg ((1 - (3 - r) / 2) * lik ((3 - r) / 4) false * lik ((3 - r) / 4) true) ((3 - r) / 2 * lik (1) false * lik (1) true) ((3 - r) / 4) (1) = (3 - r) / 4 ∧
    (1 - (r - 1) / 2) * lik (0) false * lik (0) false + (r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) false = (1 + r) / 8 ∧
    wavg ((1 - (r - 1) / 2) * lik (0) false * lik (0) false) ((r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) false) (0) ((1 + r) / 4) = (5 * r - 11) / 4 ∧
    (1 - (r - 1) / 2) * lik (0) true * lik (0) true + (r - 1) / 2 * lik ((1 + r) / 4) true * lik ((1 + r) / 4) true = (1 + r) / 8 ∧
    wavg ((1 - (r - 1) / 2) * lik (0) true * lik (0) true) ((r - 1) / 2 * lik ((1 + r) / 4) true * lik ((1 + r) / 4) true) (0) ((1 + r) / 4) = (1 + r) / 4 ∧
    (1 - (r - 1) / 2) * lik (0) false * lik (0) true + (r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) true = (3 - r) / 8 ∧
    wavg ((1 - (r - 1) / 2) * lik (0) false * lik (0) true) ((r - 1) / 2 * lik ((1 + r) / 4) false * lik ((1 + r) / 4) true) (0) ((1 + r) / 4) = (1 + r) / 4 :=
  table5_profiles

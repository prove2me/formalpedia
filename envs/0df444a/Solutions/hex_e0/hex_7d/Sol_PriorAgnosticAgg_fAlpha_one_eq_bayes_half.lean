-- Prove2me | solution 1 for PriorAgnosticAgg.fAlpha_one_eq_bayes_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:34:55.515022+00:00
-- url     : https://prove2.me/submissions/06b5b491-debb-44b0-a97e-63e176cd7d04

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

/-- Section 3.1 (arXiv:2604.24517v2, p. 9): `f_α` implements Bayesian log-odds pooling on the canonical
scale `θ₁ ← 0, θ₂ ← 1`; with `α = 1` it is exactly the known-`{0,1}` CI Bayesian forecast with prior mean
`μ = 1/2`: for reports `x₁, x₂ ∈ (0,1)`,
`f_1(x₁, x₂) = x₁x₂ / (x₁x₂ + (1−x₁)(1−x₂)) = g(1/2, x₁, x₂)`. -/
theorem fAlpha_one_eq_bayes_half (x₁ x₂ : ℝ) (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1) (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    fAlpha 1 x₁ x₂ = x₁ * x₂ / (x₁ * x₂ + (1 - x₁) * (1 - x₂)) ∧
    fAlpha 1 x₁ x₂ = x₁ * x₂ * (1 - 1 / 2) / (x₁ * x₂ * (1 - 1 / 2) + (1 - x₁) * (1 - x₂) * (1 / 2)) := by
  obtain ⟨a0, a1⟩ := h₁; obtain ⟨b0, b1⟩ := h₂
  have e : fAlpha 1 x₁ x₂ = x₁ * x₂ / (x₁ * x₂ + (1 - x₁) * (1 - x₂)) := by
    unfold fAlpha
    rw [if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2]),
      if_neg (by intro h; rcases h with h | h <;> linarith),
      if_neg (by intro h; rcases h with h | h <;> linarith), Real.rpow_one, Real.rpow_one]
    have hx1 : x₁ ≠ 0 := by linarith
    have hx2 : x₂ ≠ 0 := by linarith
    have hpos : 0 < x₁ * x₂ + (1 - x₁) * (1 - x₂) := by
      have := mul_pos a0 b0; have := mul_pos (sub_pos.2 a1) (sub_pos.2 b1); linarith
    field_simp
  refine ⟨e, ?_⟩
  rw [e]
  have hpos : 0 < x₁ * x₂ + (1 - x₁) * (1 - x₂) := by
    have := mul_pos a0 b0; have := mul_pos (sub_pos.2 a1) (sub_pos.2 b1); linarith
  field_simp
  ring

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (x₁ x₂ : ℝ) (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1) (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    fAlpha 1 x₁ x₂ = x₁ * x₂ / (x₁ * x₂ + (1 - x₁) * (1 - x₂)) ∧
    fAlpha 1 x₁ x₂ = x₁ * x₂ * (1 - 1 / 2) / (x₁ * x₂ * (1 - 1 / 2) + (1 - x₁) * (1 - x₂) * (1 / 2)) :=
  fAlpha_one_eq_bayes_half x₁ x₂ h₁ h₂

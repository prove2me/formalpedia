-- Prove2me | Theorems.hex_14.hex_95.Thm_PayPersuade_lemma_6
-- name    : PayPersuade.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:44.208495+00:00
-- url     : https://prove2.me/theorems/14959eeb-68a1-5bd9-8f23-5a4c627e62aa
-- title:
--   Lemma 6 (Prices) — continuity and single crossing of the slack, monotone price threshold
-- statement:
--   In the manager–worker game (Θ = [θ̲, θ̄], A = [θ̲, αθ̄ + (1−α)s], α ∈ [1/2, 1), i.i.d. states), let X be the rent function. The following hold. For every θ ∈ Θ, ω(·, θ) is continuous on [0, ∞). For every θ ∈ Θ, ω(·, θ) crosses 0 at most once, from negative to positive: if 0 ≤ λ₁ < λ₂, then ω(λ₁, θ) ≥ 0 implies ω(λ₂, θ) ≥ 0, and ω(λ₁, θ) > 0 implies ω(λ₂, θ) > 0. And Λ(θ) is nondecreasing in |b(θ)|: |b(θ)| ≤ |b(θ′)| implies Λ(θ) ≤ Λ(θ′).
--
--   Differences from the source:
--   - reading: "crosses 0 at most once, from negative to positive" → for every θ, the standard single-crossing property (ω(λ₁, θ) ≥ 0 ⇒ ω(λ₂, θ) ≥ 0 and ω(λ₁, θ) > 0 ⇒ ω(λ₂, θ) > 0 for λ₁ < λ₂); reason: this is the sign pattern the words describe, and it holds at every θ (the proof's stronger at-most-one-zero form needs X > 0 and fails at θ = s under a point-mass prior, where X ≡ 0 and ω(·, θ) ≡ 0, so it is not stated)
--   - encoding: "X(λ) be the unique solution" → X is any function satisfying the fixed-point equation at every λ ≥ 0; reason: the equation has exactly one solution for each λ (it is a δ-contraction in X), so the hypothesis pins X down
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Lemma 6, p. 47

import Definitions.hex_ff.hex_d6.Def_PayPersuade_Autonomy

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Lemma 6 (Prices; arXiv:2503.06007v6, p. 47). For each state `θ`, `ω(·, θ)` is continuous on
`[0, ∞)` and crosses `0` at most once, from negative to positive (for every `θ`, in the
single-crossing sense: `ω(λ₁, θ) ≥ 0` implies `ω(λ₂, θ) ≥ 0`, and `ω(λ₁, θ) > 0` implies
`ω(λ₂, θ) > 0`, for `λ₁ < λ₂`); and `Λ(θ)` is nondecreasing in `|b(θ)|`. -/
theorem lemma_6 {θlo θhi α s : ℝ}
    (E : Env (Set.Icc θlo θhi) (Set.Icc θlo (α * θhi + (1 - α) * s)) Unit)
    (μ₀ : Belief (Set.Icc θlo θhi)) (hA : IsAutonomy E μ₀)
    (X : ℝ → ℝ) (hX : IsRentFunction E μ₀ X) :
    (∀ θ ∈ Set.Icc θlo θhi, ContinuousOn (fun lam => slack E X lam θ) (Set.Ici 0)) ∧
    (∀ θ ∈ Set.Icc θlo θhi, ∀ lam₁ lam₂ : ℝ, 0 ≤ lam₁ → lam₁ < lam₂ →
      (0 ≤ slack E X lam₁ θ → 0 ≤ slack E X lam₂ θ) ∧
      (0 < slack E X lam₁ θ → 0 < slack E X lam₂ θ)) ∧
    ∀ θ ∈ Set.Icc θlo θhi, ∀ θ' ∈ Set.Icc θlo θhi, |wedge α s θ| ≤ |wedge α s θ'| →
      priceThreshold E X θ ≤ priceThreshold E X θ' := by sorry

end PayPersuade

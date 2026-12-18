-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_known_marginal_01_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:11:22.48742+00:00
-- url     : https://prove2.me/submissions/ef90530b-d6e9-4991-938c-03ab74b1d71a

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

/-- The Bayesian formula `g(μ, x₁, x₂)` with the prior mean `μ`. -/
noncomputable abbrev gB (μ x₁ x₂ : ℝ) : ℝ :=
  x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)

lemma term_zero (lam a₁ b₁ a₂ b₂ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    ((1 - lam) * a₁ * a₂ + lam * b₁ * b₂) *
      (gB lam (wavg ((1 - lam) * a₁) (lam * b₁) 0 1) (wavg ((1 - lam) * a₂) (lam * b₂) 0 1)
        - wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) 0 1) ^ 2 = 0 := by
  have hm : 0 < 1 - lam := by linarith
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ (1 - lam) * a₁ * a₂ + lam * b₁ * b₂) with hW | hW
  · rw [← hW]; ring
  · have hD₁ : 0 < (1 - lam) * a₁ + lam * b₁ := by
      rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ (1 - lam) * a₁ + lam * b₁) with h | h
      · have e1 : (1 - lam) * a₁ = 0 := by nlinarith [mul_nonneg hm.le ha₁, mul_nonneg hl0.le hb₁]
        have e2 : lam * b₁ = 0 := by nlinarith [mul_nonneg hm.le ha₁, mul_nonneg hl0.le hb₁]
        exfalso; have : (1 - lam) * a₁ * a₂ + lam * b₁ * b₂ = 0 := by rw [e1, e2]; ring
        linarith
      · exact h
    have hD₂ : 0 < (1 - lam) * a₂ + lam * b₂ := by
      rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ (1 - lam) * a₂ + lam * b₂) with h | h
      · have e1 : (1 - lam) * a₂ = 0 := by nlinarith [mul_nonneg hm.le ha₂, mul_nonneg hl0.le hb₂]
        have e2 : lam * b₂ = 0 := by nlinarith [mul_nonneg hm.le ha₂, mul_nonneg hl0.le hb₂]
        exfalso; have : (1 - lam) * a₁ * a₂ + lam * b₁ * b₂ = 0 := by
          have : (1 - lam) * a₁ * a₂ + lam * b₁ * b₂ = a₁ * ((1 - lam) * a₂) + b₁ * (lam * b₂) := by ring
          rw [this, e1, e2]; ring
        linarith
      · exact h
    have key : gB lam (wavg ((1 - lam) * a₁) (lam * b₁) 0 1) (wavg ((1 - lam) * a₂) (lam * b₂) 0 1)
        = wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) 0 1 := by
      have n1 := hD₁.ne'
      have n2 := hD₂.ne'
      unfold gB wavg
      have hx₁ : (1 - lam) * a₁ * 0 + lam * b₁ * 1 = lam * b₁ := by ring
      have hx₂ : (1 - lam) * a₂ * 0 + lam * b₂ * 1 = lam * b₂ := by ring
      have hq : (1 - lam) * a₁ * a₂ * 0 + lam * b₁ * b₂ * 1 = lam * b₁ * b₂ := by ring
      rw [hx₁, hx₂, hq]
      have e1 : 1 - lam * b₁ / ((1 - lam) * a₁ + lam * b₁) = (1 - lam) * a₁ / ((1 - lam) * a₁ + lam * b₁) := by
        field_simp; ring
      have e2 : 1 - lam * b₂ / ((1 - lam) * a₂ + lam * b₂) = (1 - lam) * a₂ / ((1 - lam) * a₂ + lam * b₂) := by
        field_simp; ring
      rw [e1, e2]
      have hden : lam * b₁ / ((1 - lam) * a₁ + lam * b₁) * (lam * b₂ / ((1 - lam) * a₂ + lam * b₂)) * (1 - lam)
          + (1 - lam) * a₁ / ((1 - lam) * a₁ + lam * b₁) * ((1 - lam) * a₂ / ((1 - lam) * a₂ + lam * b₂)) * lam
          = lam * (1 - lam) * ((1 - lam) * a₁ * a₂ + lam * b₁ * b₂) /
              (((1 - lam) * a₁ + lam * b₁) * ((1 - lam) * a₂ + lam * b₂)) := by
        field_simp; ring
      rw [hden]
      have n3 := hW.ne'
      have n4 : lam * (1 - lam) ≠ 0 := by positivity
      field_simp
    rw [key]; ring

/-- With the known state space `{0,1}` and the true prior mean `μ = λ ∈ (0,1)`, the Bayesian formula
`g(μ, x₁, x₂)` has zero regret on every conditionally independent binary-signal structure. -/
theorem binRegret_known_marginal_01_zero (lam u₁ v₁ u₂ v₂ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => x₁ * x₂ * (1 - lam) / (x₁ * x₂ * (1 - lam) + (1 - x₁) * (1 - x₂) * lam))
      0 1 lam u₁ v₁ u₂ v₂ = 0 := by
  obtain ⟨hu₁0, hu₁1⟩ := hu₁; obtain ⟨hv₁0, hv₁1⟩ := hv₁
  obtain ⟨hu₂0, hu₂1⟩ := hu₂; obtain ⟨hv₂0, hv₂1⟩ := hv₂
  unfold binRegret
  have hl : ∀ (u : ℝ) (s : Bool), 0 ≤ u → u ≤ 1 → 0 ≤ lik u s := by
    intro u s h0 h1; cases s <;> simp [lik] <;> linarith
  refine Finset.sum_eq_zero (fun s₁ _ => Finset.sum_eq_zero (fun s₂ _ => ?_))
  exact term_zero lam (lik u₁ s₁) (lik v₁ s₁) (lik u₂ s₂) (lik v₂ s₂) hl0 hl1
    (hl _ _ hu₁0 hu₁1) (hl _ _ hv₁0 hv₁1) (hl _ _ hu₂0 hu₂1) (hl _ _ hv₂0 hv₂1)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (lam u₁ v₁ u₂ v₂ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => x₁ * x₂ * (1 - lam) / (x₁ * x₂ * (1 - lam) + (1 - x₁) * (1 - x₂) * lam))
      0 1 lam u₁ v₁ u₂ v₂ = 0 :=
  binRegret_known_marginal_01_zero lam u₁ v₁ u₂ v₂ hl0 hl1 hu₁ hv₁ hu₂ hv₂

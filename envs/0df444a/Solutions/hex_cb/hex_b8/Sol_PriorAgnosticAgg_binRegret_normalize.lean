-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_normalize
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:56:36.932608+00:00
-- url     : https://prove2.me/submissions/fe5e4f6a-945d-4724-af51-ad237becdf53

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

lemma wavg_affine (a b θ₁ θ₂ : ℝ) (h : a + b ≠ 0) : wavg a b θ₁ θ₂ = θ₁ + (θ₂ - θ₁) * wavg a b 0 1 := by
  unfold wavg; field_simp; ring

lemma norm_term (f : ℝ → ℝ → ℝ) (θ₁ θ₂ a₁ b₁ a₂ b₂ c d : ℝ) (hθ : θ₁ < θ₂) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a₁ + b₁ = 0 → c + d = 0) (h2 : a₂ + b₂ = 0 → c + d = 0) :
    (c + d) * (f (wavg a₁ b₁ θ₁ θ₂) (wavg a₂ b₂ θ₁ θ₂) - wavg c d θ₁ θ₂) ^ 2 =
      (θ₂ - θ₁) ^ 2 * ((c + d) *
        ((fun p₁ p₂ => (f (θ₁ + (θ₂ - θ₁) * p₁) (θ₁ + (θ₂ - θ₁) * p₂) - θ₁) / (θ₂ - θ₁))
          (wavg a₁ b₁ 0 1) (wavg a₂ b₂ 0 1) - wavg c d 0 1) ^ 2) := by
  rcases (add_nonneg hc hd).eq_or_lt with h0 | h0
  · rw [← h0]; ring
  have n1 : a₁ + b₁ ≠ 0 := fun h => by linarith [h1 h]
  have n2 : a₂ + b₂ ≠ 0 := fun h => by linarith [h2 h]
  have hD : θ₂ - θ₁ ≠ 0 := by linarith
  rw [wavg_affine a₁ b₁ θ₁ θ₂ n1, wavg_affine a₂ b₂ θ₁ θ₂ n2, wavg_affine c d θ₁ θ₂ h0.ne']
  field_simp
  ring

theorem binRegret_normalize (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hθ : θ₁ < θ₂)
    (hlam : lam ∈ Set.Icc (0:ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ = (θ₂ - θ₁) ^ 2 *
      binRegret (fun p₁ p₂ => (f (θ₁ + (θ₂ - θ₁) * p₁) (θ₁ + (θ₂ - θ₁) * p₂) - θ₁) / (θ₂ - θ₁))
        0 1 lam u₁ v₁ u₂ v₂ := by
  unfold binRegret
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  have hl : ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 → ∀ s, 0 ≤ lik u s := by
    intro u hu s; cases s <;> simp [lik] <;> linarith [hu.1, hu.2]
  have hA1 := mul_nonneg (by linarith [hlam.2] : (0:ℝ) ≤ 1 - lam) (hl _ hu₁ s₁)
  have hB1 := mul_nonneg hlam.1 (hl _ hv₁ s₁)
  have hA2 := mul_nonneg (by linarith [hlam.2] : (0:ℝ) ≤ 1 - lam) (hl _ hu₂ s₂)
  have hB2 := mul_nonneg hlam.1 (hl _ hv₂ s₂)
  exact norm_term f θ₁ θ₂ _ _ _ _ _ _ hθ (mul_nonneg hA1 (hl _ hu₂ s₂)) (mul_nonneg hB1 (hl _ hv₂ s₂))
    (fun h => by
      have e1 : (1 - lam) * lik u₁ s₁ = 0 := by linarith
      have e2 : lam * lik v₁ s₁ = 0 := by linarith
      rw [e1, e2]; ring)
    (fun h => by
      have e1 : (1 - lam) * lik u₂ s₂ = 0 := by linarith
      have e2 : lam * lik v₂ s₂ = 0 := by linarith
      rw [show (1 - lam) * lik u₁ s₁ * lik u₂ s₂ = lik u₁ s₁ * ((1 - lam) * lik u₂ s₂) by ring,
        show lam * lik v₁ s₁ * lik v₂ s₂ = lik v₁ s₁ * (lam * lik v₂ s₂) by ring, e1, e2]; ring)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hθ : θ₁ < θ₂)
    (hlam : lam ∈ Set.Icc (0:ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ = (θ₂ - θ₁) ^ 2 *
      binRegret (fun p₁ p₂ => (f (θ₁ + (θ₂ - θ₁) * p₁) (θ₁ + (θ₂ - θ₁) * p₂) - θ₁) / (θ₂ - θ₁))
        0 1 lam u₁ v₁ u₂ v₂ :=
  binRegret_normalize f θ₁ θ₂ lam u₁ v₁ u₂ v₂ hθ hlam hu₁ hv₁ hu₂ hv₂

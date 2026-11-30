-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_18_ratios
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:43:51.311862+00:00
-- url     : https://prove2.me/submissions/03307f71-8431-4dde-8883-d22369f1dc17

import Mathlib

set_option autoImplicit false

theorem solution
    (N : ℕ) (hN : Odd N) :
    (∀ z : ℂ, z ^ N = 1 → (-z) ^ N ≠ 1) ∧
    (∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ¬ ((-(a / b)) ^ N = 1 ∧ (-(b / c)) ^ N = 1 ∧ (-(a / c)) ^ N = 1)) ∧
    (∀ ρ δ γ : ℂ, γ ≠ 0 → δ ^ N = 1 → γ ^ N = 1 →
      (-(-γ)) ^ N = 1 ∧ (-(-δ * γ⁻¹)) ^ N = 1 ∧ (-γ) * (-δ * γ⁻¹) = δ ∧
      ρ * (ρ * δ) = (ρ * -γ) * (ρ * (-δ * γ⁻¹))) := by
  have hneg : ∀ z : ℂ, (-z) ^ N = -(z ^ N) := fun z => hN.neg_pow z
  have disj : ∀ z : ℂ, z ^ N = 1 → (-z) ^ N ≠ 1 := by
    intro z hz h; rw [hneg, hz] at h; norm_num at h
  refine ⟨disj, ?_, ?_⟩
  · rintro a b c ha hb hc ⟨h1, h2, h3⟩
    have hprod : (a / c) ^ N = 1 := by
      have : a / c = (-(a / b)) * (-(b / c)) := by field_simp
      rw [this, mul_pow, h1, h2, one_mul]
    exact disj _ hprod h3
  · intro ρ δ γ hγ hδ hγN
    refine ⟨by rw [neg_neg, hγN], ?_, by field_simp, by field_simp⟩
    rw [neg_mul, neg_neg, mul_pow, inv_pow, hδ, hγN, inv_one, one_mul]

-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_prices_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:06:22.823153+00:00
-- url     : https://prove2.me/submissions/77c4b274-1ed6-4e71-8fcb-d1679ccfd241

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_93.Thm_CarbonPricingTraffic_section_7_price_corridor_equilibrium_flow_unique

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (h₁ : ∀ j, lo j ≤ l₁ j ∧ l₁ j ≤ hi j) (h₂ : ∀ j, lo j ≤ l₂ j ∧ l₂ j ≤ hi j)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂)
    (hup₁ : ∀ j, lo j < l₁ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₁)
    (hdown₁ : ∀ j, l₁ j < hi j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B j)
    (hup₂ : ∀ j, lo j < l₂ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₂)
    (hdown₂ : ∀ j, l₂ j < hi j → Inst.totalExt (Inst.constExt g) j x₂ ≤ B j)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let l : J → ℝ := fun j => (1 - t) * l₁ j + t * l₂ j
    (∀ j, lo j ≤ l j ∧ l j ≤ hi j) ∧ x₁ ∈ N.WE τ (Inst.constExt g) l ∧
      (∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x₁) ∧
      (∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B j) := by
  intro l
  obtain ⟨hx, -⟩ := section_7_price_corridor_equilibrium_flow_unique N τ μ hμ hsm g B lo hi
    l₁ l₂ x₁ x₂ h₁ h₂ hx₁ hx₂ hup₁ hdown₁ hup₂ hdown₂
  subst hx
  have ht1' : 0 ≤ 1 - t := by linarith
  refine ⟨fun j => ⟨?_, ?_⟩, ⟨hx₁.1, fun i p q hp => ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
  · have := (h₁ j).1; have := (h₂ j).1
    show lo j ≤ (1 - t) * l₁ j + t * l₂ j
    nlinarith
  · have := (h₁ j).2; have := (h₂ j).2
    show (1 - t) * l₁ j + t * l₂ j ≤ hi j
    nlinarith
  · have e1 := hx₁.2 i p q hp
    have e2 := hx₂.2 i p q hp
    have hc : ∀ r : N.P i, Inst.pricedCost τ (Inst.constExt g) l x₁ ⟨i, r⟩ =
        (1 - t) * Inst.pricedCost τ (Inst.constExt g) l₁ x₁ ⟨i, r⟩ +
          t * Inst.pricedCost τ (Inst.constExt g) l₂ x₁ ⟨i, r⟩ := by
      intro r
      simp only [Inst.pricedCost, l, Inst.constExt, add_mul, Finset.sum_add_distrib,
        mul_add, Finset.mul_sum]
      have : ∀ j, (1 - t) * l₁ j * g j ⟨i, r⟩ = (1 - t) * (l₁ j * g j ⟨i, r⟩) := fun j => by ring
      have h2 : ∀ j, t * l₂ j * g j ⟨i, r⟩ = t * (l₂ j * g j ⟨i, r⟩) := fun j => by ring
      simp only [this, h2]
      ring
    rw [hc p, hc q]
    nlinarith [mul_le_mul_of_nonneg_left e1 ht1', mul_le_mul_of_nonneg_left e2 ht0]
  · by_cases h1 : lo j < l₁ j
    · exact hup₁ j h1
    · by_cases h2 : lo j < l₂ j
      · exact hup₂ j h2
      · push Not at h1 h2
        exfalso
        have : (1 - t) * l₁ j + t * l₂ j ≤ lo j := by nlinarith
        exact absurd hj (not_lt.mpr this)
  · by_cases h1 : l₁ j < hi j
    · exact hdown₁ j h1
    · by_cases h2 : l₂ j < hi j
      · exact hdown₂ j h2
      · push Not at h1 h2
        exfalso
        have : hi j ≤ (1 - t) * l₁ j + t * l₂ j := by nlinarith
        exact absurd hj (not_lt.mpr this)

-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_credit_price_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:08:04.98784+00:00
-- url     : https://prove2.me/submissions/124041ad-6dff-4802-9e6e-3faee119151f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_1b.hex_01.Thm_CarbonPricingTraffic_section_5_3_market_monotone_uniqueness

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hsmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (B : ℝ) (t₁ t₂ : ℝ) (x₁ x₂ : N.Flow)
    (ht₁ : 0 ≤ t₁) (hx₁ : x₁ ∈ N.WE1 τ g0 t₁) (hB₁ : N.G1 g0 x₁ ≤ B)
    (hc₁ : t₁ * (N.G1 g0 x₁ - B) = 0)
    (ht₂ : 0 ≤ t₂) (hx₂ : x₂ ∈ N.WE1 τ g0 t₂) (hB₂ : N.G1 g0 x₂ ≤ B)
    (hc₂ : t₂ * (N.G1 g0 x₂ - B) = 0)
    (i : N.I) (p q : N.P i) (hp : 0 < x₁ ⟨i, p⟩) (hq : 0 < x₁ ⟨i, q⟩)
    (hg : g0 ⟨i, p⟩ ≠ g0 ⟨i, q⟩) :
    t₁ = t₂ ∧ x₁ = x₂ := by
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x hx y hy
    by_cases h : x = y
    · subst h; simp
    · exact (hsmon x hx y hy h).le
  have U := section_5_3_market_monotone_uniqueness N τ hmon (fun (_ : Unit) => g0) (fun _ => B)
    (fun _ => t₁) (fun _ => t₂) x₁ x₂ (fun _ => ht₁) hx₁ (fun _ => hB₁) (fun _ => hc₁)
    (fun _ => ht₂) hx₂ (fun _ => hB₂) (fun _ => hc₂)
  have hx : x₁ = x₂ := U.2.2.2 hsmon
  refine ⟨?_, hx⟩
  have cost : ∀ (t : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => t) x ip = τ x ip + t * g0 ip := by
    intro t x ip
    simp [Inst.pricedCost, Inst.single]
  have e1p := hx₁.2 i p q hp
  have e1q := hx₁.2 i q p hq
  rw [hx] at hp hq
  have e2p := hx₂.2 i p q hp
  have e2q := hx₂.2 i q p hq
  rw [cost, cost] at e1p e1q e2p e2q
  rw [← hx] at e2p e2q
  have h1 : τ x₁ ⟨i, p⟩ + t₁ * g0 ⟨i, p⟩ = τ x₁ ⟨i, q⟩ + t₁ * g0 ⟨i, q⟩ := le_antisymm e1p e1q
  have h2 : τ x₁ ⟨i, p⟩ + t₂ * g0 ⟨i, p⟩ = τ x₁ ⟨i, q⟩ + t₂ * g0 ⟨i, q⟩ := le_antisymm e2p e2q
  have h3 : (t₁ - t₂) * (g0 ⟨i, p⟩ - g0 ⟨i, q⟩) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact absurd (sub_eq_zero.1 h) hg

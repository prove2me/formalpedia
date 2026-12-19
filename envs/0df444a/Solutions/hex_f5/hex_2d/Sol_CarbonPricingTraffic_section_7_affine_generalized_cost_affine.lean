-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_generalized_cost_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:15:34.473547+00:00
-- url     : https://prove2.me/submissions/2467eca1-2918-492c-88ed-80f4df584ae6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a5.hex_9f.Thm_CarbonPricingTraffic_section_7_affine_strictly_monotone_curve
import Theorems.hex_28.hex_83.Thm_CarbonPricingTraffic_section_7_affine_emission_change_identity

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
      let S : ℝ → Set N.Path := fun l =>
        {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
      let C : ℝ → ℝ := fun l => ∑ p, (τ (xf l) p + l * g0 p) * xf l p
      ∃ F : Finset (Set N.Path), F.card ≤ 2 ^ Fintype.card N.Path ∧
        (∀ l, 0 ≤ l → S l ∈ F) ∧
        ∀ S₀ ∈ F, ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ → S l₂ = S₀ →
          C (μ * l₁ + (1 - μ) * l₂) = μ * C l₁ + (1 - μ) * C l₂ := by
  intro τ
  obtain ⟨xf, hu, F, hFc, hF, hconv⟩ := section_7_affine_strictly_monotone_curve N A b g0 hA
  refine ⟨xf, hu, F, hFc, hF, ?_⟩
  intro S₀ hS₀ l₁ l₂ μ h1 h2 hμ0 hμ1 e1 e2
  obtain ⟨-, hx, -⟩ := hconv S₀ hS₀ l₁ l₂ μ h1 h2 hμ0 hμ1 e1 e2
  have hmem : ∀ l, xf l ∈ N.WE1 τ g0 l := fun l => (hu l (xf l)).mpr rfl
  have hid := section_7_affine_emission_change_identity N A b g0 (xf l₁) (xf l₂) l₁ l₂
    (hmem l₁) (hmem l₂) (fun ip => by
      have := congrArg (fun s : Set N.Path => ip ∈ s) (e1.trans e2.symm)
      exact Iff.of_eq this)
  simp only [Inst.G1] at hid
  set x₁ := xf l₁
  set x₂ := xf l₂
  have hxm : xf (μ * l₁ + (1 - μ) * l₂) = fun p => μ * x₁ p + (1 - μ) * x₂ p := by
    rw [hx]; funext p; simp [smul_eq_mul]
  show ∑ p, (τ (xf (μ * l₁ + (1 - μ) * l₂)) p + (μ * l₁ + (1 - μ) * l₂) * g0 p) *
      xf (μ * l₁ + (1 - μ) * l₂) p =
    μ * ∑ p, (τ x₁ p + l₁ * g0 p) * x₁ p + (1 - μ) * ∑ p, (τ x₂ p + l₂ * g0 p) * x₂ p
  rw [hxm]
  have hin : ∀ p, ∑ q, A p q * (μ * x₁ q + (1 - μ) * x₂ q) =
      μ * ∑ q, A p q * x₁ q + (1 - μ) * ∑ q, A p q * x₂ q := by
    intro p
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _; ring
  have hd : ∀ p, ∑ q, A p q * (x₂ q - x₁ q) = ∑ q, A p q * x₂ q - ∑ q, A p q * x₁ q := by
    intro p
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _; ring
  simp only [hd] at hid
  have hz : ∑ p, ((x₂ p - x₁ p) * (∑ q, A p q * x₂ q - ∑ q, A p q * x₁ q) +
      (l₂ - l₁) * (g0 p * x₂ p - g0 p * x₁ p)) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    linarith
  have key : ∑ p, (τ (fun p => μ * x₁ p + (1 - μ) * x₂ p) p + (μ * l₁ + (1 - μ) * l₂) * g0 p) *
      (μ * x₁ p + (1 - μ) * x₂ p) -
      (μ * ∑ p, (τ x₁ p + l₁ * g0 p) * x₁ p + (1 - μ) * ∑ p, (τ x₂ p + l₂ * g0 p) * x₂ p) =
      ∑ p, -(μ * (1 - μ)) * ((x₂ p - x₁ p) * (∑ q, A p q * x₂ q - ∑ q, A p q * x₁ q) +
        (l₂ - l₁) * (g0 p * x₂ p - g0 p * x₁ p)) := by
    simp only [τ, hin]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  rw [← Finset.mul_sum, hz, mul_zero] at key
  linarith

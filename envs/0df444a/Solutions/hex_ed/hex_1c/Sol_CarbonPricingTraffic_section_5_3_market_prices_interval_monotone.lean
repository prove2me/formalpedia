-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_prices_interval_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:26:16.713466+00:00
-- url     : https://prove2.me/submissions/a0ce523a-6533-4baf-a366-fe8ed35413b2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
import Theorems.hex_75.hex_f4.Thm_CarbonPricingTraffic_section_5_3_market_prices_closed_general
import Theorems.hex_66.hex_b7.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_exists_continuous
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) (B : ℝ) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t}.Nonempty ∧
      IsClosed {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} ∧
      Convex ℝ {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} ∧
      ∀ t₁ t t₂ : ℝ, N.IsMarketEqPrice τ g0 B t₁ → N.IsMarketEqPrice τ g0 B t₂ → t₁ < t → t < t₂ →
        ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x = B := by
  set S := {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} with hS
  -- monotonicity of G in the price (Lemma 4.1 for monotone costs, one class)
  have hmono : ∀ s₁ s₂ : ℝ, s₁ < s₂ → ∀ x₁ ∈ N.WE1 τ g0 s₁, ∀ x₂ ∈ N.WE1 τ g0 s₂,
      N.G1 g0 x₂ ≤ N.G1 g0 x₁ := by
    intro s₁ s₂ hs x₁ hx₁ x₂ hx₂
    exact (lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => g0) (fun _ => s₁) (fun _ => s₂)
      x₁ x₂ hx₁ hx₂).2.2 () (fun k hk => absurd rfl hk) hs
  have hmid : ∀ t₁ t t₂ : ℝ, N.IsMarketEqPrice τ g0 B t₁ → N.IsMarketEqPrice τ g0 B t₂ →
      t₁ < t → t < t₂ → ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x = B := by
    rintro t₁ t t₂ ⟨x₁, ht₁, hx₁, hB₁, -⟩ ⟨x₂, ht₂, hx₂, -, hc₂⟩ h1 h2 x hx
    have hpos : t₂ ≠ 0 := by linarith
    have hG₂ : N.G1 g0 x₂ = B := by
      have := (mul_eq_zero.1 hc₂).resolve_left hpos
      linarith
    have a1 := hmono t₁ t h1 x₁ hx₁ x hx
    have a2 := hmono t t₂ h2 x hx x₂ hx₂
    linarith
  have hcont : ∀ t : ℝ, ContinuousOn (Inst.pricedCost τ (N.single g0) (fun _ => t)) N.feasible := by
    intro t
    refine continuousOn_pi.2 fun ip => ?_
    have hc : ContinuousOn (fun y : N.Flow => ∑ j : Unit, (fun _ => t) j * N.single g0 j y ip)
        N.feasible := by
      simp only [Inst.single]
      exact continuousOn_const
    exact ((continuous_apply ip).comp_continuousOn hτ).add hc
  refine ⟨?_, ?_, ?_, hmid⟩
  · obtain ⟨t, ht, x, hx, h1, h2⟩ := section_5_3_market_equilibrium_exists_continuous N τ hτ g0 hg0 B hfeas
    exact ⟨t, ht, x, ht, hx, h1, h2⟩
  · have hcl := section_5_3_market_prices_closed_general N τ hτ (fun _ ip => g0 ip)
      continuousOn_const B
    convert hcl using 1
    ext t
    constructor
    · rintro ⟨ht, x, -, hx, h1, h2⟩
      exact ⟨ht, x, hx, h1, h2⟩
    · rintro ⟨ht, x, hx, h1, h2⟩
      exact ⟨ht, x, ht, hx, h1, h2⟩
  · rw [convex_iff_ordConnected]
    refine ⟨fun t₁ h₁ t₂ h₂ t ht => ?_⟩
    rcases eq_or_lt_of_le ht.1 with e | hlt1
    · rw [← e]; exact h₁
    rcases eq_or_lt_of_le ht.2 with e | hlt2
    · rw [e]; exact h₂
    obtain ⟨x, -, -, hw⟩ := lemma_3_1_wardrop_existence N _ (hcont t)
    have hx : x ∈ N.WE1 τ g0 t := hw
    have ht0 : 0 ≤ t := le_trans h₁.1 ht.1
    have hG := hmid t₁ t t₂ h₁.2 h₂.2 hlt1 hlt2 x hx
    exact ⟨ht0, x, ht0, hx, le_of_eq hG, by rw [hG, sub_self, mul_zero]⟩

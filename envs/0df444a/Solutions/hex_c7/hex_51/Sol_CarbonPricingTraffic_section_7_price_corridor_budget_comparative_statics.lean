-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_budget_comparative_statics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:30:51.929744+00:00
-- url     : https://prove2.me/submissions/7713c52b-6304-4f36-8cf6-238008e05267

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (lo hi B₁ B₂ l₁ l₂ : ℝ) (x₁ x₂ : N.Flow)
    (h₁ : lo ≤ l₁ ∧ l₁ ≤ hi) (h₂ : lo ≤ l₂ ∧ l₂ ≤ hi)
    (hx₁ : x₁ ∈ N.WE1 τ g l₁) (hx₂ : x₂ ∈ N.WE1 τ g l₂)
    (hup₁ : lo < l₁ → B₁ ≤ N.G1 g x₁) (hdown₁ : l₁ < hi → N.G1 g x₁ ≤ B₁)
    (hup₂ : lo < l₂ → B₂ ≤ N.G1 g x₂) (hdown₂ : l₂ < hi → N.G1 g x₂ ≤ B₂) :
    (B₁ ≤ B₂ → N.G1 g x₁ ≤ N.G1 g x₂) ∧ (B₁ < B₂ → l₂ ≤ l₁) := by
  have R12 := section_7_robust_price_implementation_error N τ μ hμ hsm g l₁ l₂ x₁ x₂ hx₁ hx₂
  have R21 := section_7_robust_price_implementation_error N τ μ hμ hsm g l₂ l₁ x₂ x₁ hx₂ hx₁
  refine ⟨fun hB => ?_, fun hB => ?_⟩
  · rcases le_or_gt l₂ l₁ with hl | hl
    · exact R21.2.1 hl
    · have a := hup₂ (lt_of_le_of_lt h₁.1 hl)
      have b := hdown₁ (lt_of_lt_of_le hl h₂.2)
      linarith
  · by_contra hl
    push Not at hl
    have a := hup₂ (lt_of_le_of_lt h₁.1 hl)
    have b := hdown₁ (lt_of_lt_of_le hl h₂.2)
    have c := R12.2.1 hl.le
    linarith

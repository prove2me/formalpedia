-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_side_constrained_carbon_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:12:27.098822+00:00
-- url     : https://prove2.me/submissions/73860931-ee5f-4a55-b33a-425eb825eeeb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (K : Set N.Flow)
    (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow) (h₁ : x₁ ∈ K) (h₂ : x₂ ∈ K)
    (hv₁ : ∀ y ∈ K, ∑ ip, (τ x₁ ip + l₁ * g0 ip) * x₁ ip ≤ ∑ ip, (τ x₁ ip + l₁ * g0 ip) * y ip)
    (hv₂ : ∀ y ∈ K, ∑ ip, (τ x₂ ip + l₂ * g0 ip) * x₂ ip ≤ ∑ ip, (τ x₂ ip + l₂ * g0 ip) * y ip) :
    (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) ≤ -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ∧
    -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ≤ 0 ∧
    (l₁ < l₂ → N.G1 g0 x₂ ≤ N.G1 g0 x₁) := by
  have a := hv₁ x₂ h₂
  have b := hv₂ x₁ h₁
  have e : (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) +
      ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) =
      (∑ ip, (τ x₁ ip + l₁ * g0 ip) * x₁ ip - ∑ ip, (τ x₁ ip + l₁ * g0 ip) * x₂ ip) +
        (∑ ip, (τ x₂ ip + l₂ * g0 ip) * x₂ ip - ∑ ip, (τ x₂ ip + l₂ * g0 ip) * x₁ ip) := by
    simp only [Inst.G1, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ip _ => ?_
    ring
  have m := hmon x₂ h₂ x₁ h₁
  have p1 : (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) ≤
      -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) := by linarith
  refine ⟨p1, by linarith, fun hl => ?_⟩
  by_contra hc
  push Not at hc
  have : 0 < (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) := mul_pos (by linarith) (by linarith)
  linarith

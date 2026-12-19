-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_direction_system
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:59:35.431902+00:00
-- url     : https://prove2.me/submissions/15d73842-81e4-4a7b-b3a9-268ff7be6c21

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (x₁ x₂ : N.Flow) (l₁ l₂ : ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    x₁ ∈ N.WE1 τ g0 l₁ → x₂ ∈ N.WE1 τ g0 l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    (∀ i : N.I, ∑ p : N.P i, (x₂ ⟨i, p⟩ - x₁ ⟨i, p⟩) = 0) ∧
    (∀ ip : N.Path, ¬ (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) →
      x₁ ip = 0 ∧ x₂ ip = 0) ∧
    (∀ (i : N.I) (p q : N.P i), (∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩) →
      (∀ r : N.P i, c l₁ x₁ ⟨i, q⟩ ≤ c l₁ x₁ ⟨i, r⟩) →
      ∑ r, A ⟨i, p⟩ r * (x₂ r - x₁ r) + (l₂ - l₁) * g0 ⟨i, p⟩ =
        ∑ r, A ⟨i, q⟩ r * (x₂ r - x₁ r) + (l₂ - l₁) * g0 ⟨i, q⟩) := by
  intro τ c hx₁ hx₂ hS
  obtain ⟨⟨h0₁, hd₁⟩, hw₁⟩ := hx₁
  obtain ⟨⟨h0₂, hd₂⟩, hw₂⟩ := hx₂
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      c l x ip = ∑ q, A ip q * x q + b ip + l * g0 ip := by
    intro l x ip
    simp only [c, Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [Finset.sum_sub_distrib, hd₁ i, hd₂ i, sub_self]
  · rintro ⟨i, p⟩ hnt
    refine ⟨?_, ?_⟩
    · rcases (h0₁ ⟨i, p⟩).lt_or_eq with hpos | hz
      · exact absurd (fun q => hw₁ i p q hpos) hnt
      · exact hz.symm
    · rcases (h0₂ ⟨i, p⟩).lt_or_eq with hpos | hz
      · exact absurd ((hS ⟨i, p⟩).2 (fun q => hw₂ i p q hpos)) hnt
      · exact hz.symm
  · intro i p q hp hq
    have hp2 := (hS ⟨i, p⟩).1 hp
    have hq2 := (hS ⟨i, q⟩).1 hq
    have e1 : c l₁ x₁ ⟨i, p⟩ = c l₁ x₁ ⟨i, q⟩ := le_antisymm (hp q) (hq p)
    have e2 : c l₂ x₂ ⟨i, p⟩ = c l₂ x₂ ⟨i, q⟩ := le_antisymm (hp2 q) (hq2 p)
    rw [hc, hc] at e1 e2
    have s : ∀ ip : N.Path, ∑ r, A ip r * (x₂ r - x₁ r) =
        ∑ r, A ip r * x₂ r - ∑ r, A ip r * x₁ r := by
      intro ip
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [s, s]
    linarith

-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_compatible_support_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:15:33.113099+00:00
-- url     : https://prove2.me/submissions/6dbb4120-8a7d-44b0-b2df-17006297b293

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ)
    (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow) (hx₁ : x₁ ∈ N.WE1 τ g0 l₁) (hx₂ : x₂ ∈ N.WE1 τ g0 l₂) :
    ((∀ (i : N.I) (p q : N.P i), 0 < x₂ ⟨i, p⟩ →
        τ x₁ ⟨i, p⟩ + l₁ * g0 ⟨i, p⟩ ≤ τ x₁ ⟨i, q⟩ + l₁ * g0 ⟨i, q⟩) →
      (∀ (i : N.I) (p q : N.P i), 0 < x₁ ⟨i, p⟩ →
        τ x₂ ⟨i, p⟩ + l₂ * g0 ⟨i, p⟩ ≤ τ x₂ ⟨i, q⟩ + l₂ * g0 ⟨i, q⟩) →
      (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
        -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip)) ∧
    ((∀ ip, 0 < x₁ ip ↔ 0 < x₂ ip) →
      (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
        -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip)) := by
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => l) x ip = τ x ip + l * g0 ip := by
    intro l x ip
    simp [Inst.pricedCost, Inst.single]
  -- if y is supported on cheapest paths of the cost vector c, and x too, then ⟨c, y - x⟩ = 0
  have orth : ∀ (c : N.Flow) (x y : N.Flow), x ∈ N.feasible → y ∈ N.feasible →
      (∀ (i : N.I) (p q : N.P i), 0 < x ⟨i, p⟩ → c ⟨i, p⟩ ≤ c ⟨i, q⟩) →
      (∀ (i : N.I) (p q : N.P i), 0 < y ⟨i, p⟩ → c ⟨i, p⟩ ≤ c ⟨i, q⟩) →
      ∑ ip, c ip * (y ip - x ip) = 0 := by
    intro c x y hx hy hxm hym
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ => ?_
    set m := Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩) with hm
    have hle : ∀ p : N.P i, m ≤ c ⟨i, p⟩ := fun p => Finset.inf'_le _ (Finset.mem_univ p)
    obtain ⟨p0, -, hp0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : N.P i => c ⟨i, p⟩)
    have key : ∀ (z : N.Flow), z ∈ N.feasible →
        (∀ (p q : N.P i), 0 < z ⟨i, p⟩ → c ⟨i, p⟩ ≤ c ⟨i, q⟩) →
        ∑ p : N.P i, c ⟨i, p⟩ * z ⟨i, p⟩ = m * N.d i := by
      intro z hz hzm
      rw [← hz.2 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases (hz.1 ⟨i, p⟩).lt_or_eq with hpos | hzero
      · have := hzm p p0 hpos
        rw [← hp0] at this
        rw [le_antisymm this (hle p)]
      · rw [← hzero]; ring
    have e : ∑ p : N.P i, c ⟨i, p⟩ * (y ⟨i, p⟩ - x ⟨i, p⟩) =
        ∑ p : N.P i, c ⟨i, p⟩ * y ⟨i, p⟩ - ∑ p : N.P i, c ⟨i, p⟩ * x ⟨i, p⟩ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [e, key y hy (hym i), key x hx (hxm i)]
    ring
  have main : (∀ (i : N.I) (p q : N.P i), 0 < x₂ ⟨i, p⟩ →
        τ x₁ ⟨i, p⟩ + l₁ * g0 ⟨i, p⟩ ≤ τ x₁ ⟨i, q⟩ + l₁ * g0 ⟨i, q⟩) →
      (∀ (i : N.I) (p q : N.P i), 0 < x₁ ⟨i, p⟩ →
        τ x₂ ⟨i, p⟩ + l₂ * g0 ⟨i, p⟩ ≤ τ x₂ ⟨i, q⟩ + l₂ * g0 ⟨i, q⟩) →
      (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
        -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) := by
    intro h12 h21
    have w₁ : ∀ (i : N.I) (p q : N.P i), 0 < x₁ ⟨i, p⟩ →
        τ x₁ ⟨i, p⟩ + l₁ * g0 ⟨i, p⟩ ≤ τ x₁ ⟨i, q⟩ + l₁ * g0 ⟨i, q⟩ := by
      intro i p q hp
      have := hx₁.2 i p q hp
      rwa [hc, hc] at this
    have w₂ : ∀ (i : N.I) (p q : N.P i), 0 < x₂ ⟨i, p⟩ →
        τ x₂ ⟨i, p⟩ + l₂ * g0 ⟨i, p⟩ ≤ τ x₂ ⟨i, q⟩ + l₂ * g0 ⟨i, q⟩ := by
      intro i p q hp
      have := hx₂.2 i p q hp
      rwa [hc, hc] at this
    have o1 := orth (fun ip => τ x₁ ip + l₁ * g0 ip) x₁ x₂ hx₁.1 hx₂.1 w₁ h12
    have o2 := orth (fun ip => τ x₂ ip + l₂ * g0 ip) x₂ x₁ hx₂.1 hx₁.1 w₂ h21
    have e : ∑ ip, (τ x₁ ip + l₁ * g0 ip) * (x₂ ip - x₁ ip) +
        ∑ ip, (τ x₂ ip + l₂ * g0 ip) * (x₁ ip - x₂ ip) =
        -(∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) +
          (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁)) := by
      simp only [Inst.G1, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ip _ => ?_
      ring
    rw [o1, o2] at e
    linarith
  refine ⟨main, fun hs => main ?_ ?_⟩
  · intro i p q hp
    have := hx₁.2 i p q ((hs ⟨i, p⟩).2 hp)
    rwa [hc, hc] at this
  · intro i p q hp
    have := hx₂.2 i p q ((hs ⟨i, p⟩).1 hp)
    rwa [hc, hc] at this

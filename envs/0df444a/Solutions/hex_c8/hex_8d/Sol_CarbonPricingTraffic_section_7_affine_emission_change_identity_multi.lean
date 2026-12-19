-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_emission_change_identity_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:26:04.574705+00:00
-- url     : https://prove2.me/submissions/5ecc0feb-cf4b-4713-8de9-87d766161499

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : J → N.Path → ℝ) (x₁ x₂ : N.Flow)
    (l₁ l₂ : J → ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : (J → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
    x₁ ∈ N.WE τ (Inst.constExt g0) l₁ → x₂ ∈ N.WE τ (Inst.constExt g0) l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    ∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
        Inst.totalExt (Inst.constExt g0) j x₁) =
      -∑ p, (x₂ p - x₁ p) * ∑ q, A p q * (x₂ q - x₁ q) := by
  intro τ c hx₁ hx₂ hS
  obtain ⟨⟨h0₁, hd₁⟩, hw₁⟩ := hx₁
  obtain ⟨⟨h0₂, hd₂⟩, hw₂⟩ := hx₂
  have hc : ∀ (l : J → ℝ) (x : N.Flow) (ip : N.Path),
      c l x ip = ∑ q, A ip q * x q + b ip + ∑ j, l j * g0 j ip := by
    intro l x ip
    simp only [c, Inst.pricedCost, Inst.constExt]
    rfl
  set Δ : N.Flow := fun p => x₂ p - x₁ p with hΔ
  set w : N.Path → ℝ := fun p => ∑ q, A p q * Δ q + ∑ j, (l₂ j - l₁ j) * g0 j p with hwdef
  -- w is the cost change on every path
  have hwc : ∀ p, w p = c l₂ x₂ p - c l₁ x₁ p := by
    intro p
    rw [hc, hc, hwdef]
    simp only [hΔ]
    have e1 : ∑ q, A p q * (x₂ q - x₁ q) = ∑ q, A p q * x₂ q - ∑ q, A p q * x₁ q := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    have e2 : ∑ j, (l₂ j - l₁ j) * g0 j p = ∑ j, l₂ j * g0 j p - ∑ j, l₁ j * g0 j p := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]; ring
  -- off the support both flows vanish
  have hoff : ∀ ip : N.Path, ¬ (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) → Δ ip = 0 := by
    rintro ⟨i, p⟩ hnt
    have a : x₁ ⟨i, p⟩ = 0 := by
      rcases (h0₁ ⟨i, p⟩).lt_or_eq with hpos | hz
      · exact absurd (fun q => hw₁ i p q hpos) hnt
      · exact hz.symm
    have b' : x₂ ⟨i, p⟩ = 0 := by
      rcases (h0₂ ⟨i, p⟩).lt_or_eq with hpos | hz
      · exact absurd ((hS ⟨i, p⟩).2 (fun q => hw₂ i p q hpos)) hnt
      · exact hz.symm
    simp only [hΔ, a, b', sub_zero]
  have hzero : ∑ p, Δ p * w p = 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hT : ∃ p₀ : N.P i, ∀ r : N.P i, c l₁ x₁ ⟨i, p₀⟩ ≤ c l₁ x₁ ⟨i, r⟩
    · obtain ⟨p₀, hp₀⟩ := hT
      have hp₀2 := (hS ⟨i, p₀⟩).1 hp₀
      have key : ∀ p : N.P i, Δ ⟨i, p⟩ * w ⟨i, p⟩ = Δ ⟨i, p⟩ * w ⟨i, p₀⟩ := by
        intro p
        by_cases hp : ∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩
        · have hp2 := (hS ⟨i, p⟩).1 hp
          rw [hwc, hwc]
          have a1 : c l₁ x₁ ⟨i, p⟩ = c l₁ x₁ ⟨i, p₀⟩ := le_antisymm (hp p₀) (hp₀ p)
          have a2 : c l₂ x₂ ⟨i, p⟩ = c l₂ x₂ ⟨i, p₀⟩ := le_antisymm (hp2 p₀) (hp₀2 p)
          rw [a1, a2]
        · rw [hoff ⟨i, p⟩ hp, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun p _ => key p, ← Finset.sum_mul]
      have : ∑ p : N.P i, Δ ⟨i, p⟩ = 0 := by
        simp only [hΔ, Finset.sum_sub_distrib, hd₁ i, hd₂ i, sub_self]
      rw [this, zero_mul]
    · push Not at hT
      refine Finset.sum_eq_zero fun p _ => ?_
      have hnt : ¬ ∀ r : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, r⟩ := by
        intro h
        obtain ⟨r, hr⟩ := hT p
        exact absurd (h r) (not_le.2 hr)
      rw [hoff ⟨i, p⟩ hnt, zero_mul]
  have hG : ∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
      Inst.totalExt (Inst.constExt g0) j x₁) = ∑ p, Δ p * ∑ j, (l₂ j - l₁ j) * g0 j p := by
    simp only [Inst.totalExt, Inst.constExt, hΔ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
  have hsplit : ∑ p, Δ p * w p =
      ∑ p, Δ p * ∑ q, A p q * Δ q + ∑ p, Δ p * ∑ j, (l₂ j - l₁ j) * g0 j p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hwdef]; ring
  rw [hG]
  have : ∑ p, (x₂ p - x₁ p) * ∑ q, A p q * (x₂ q - x₁ q) = ∑ p, Δ p * ∑ q, A p q * Δ q := rfl
  rw [this]
  linarith

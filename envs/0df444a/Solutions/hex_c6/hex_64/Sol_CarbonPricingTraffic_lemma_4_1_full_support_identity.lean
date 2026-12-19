-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_full_support_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:04:59.445959+00:00
-- url     : https://prove2.me/submissions/c7c8712e-32c2-4b67-821b-96faaa3d3c25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ)
    (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow) (hx₁ : x₁ ∈ N.WE1 τ g0 l₁) (hx₂ : x₂ ∈ N.WE1 τ g0 l₂)
    (hp₁ : ∀ ip, 0 < x₁ ip) (hp₂ : ∀ ip, 0 < x₂ ip) :
    (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) = -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ∧
    ∀ (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ), (∀ x ip, τ x ip = ∑ jq, A ip jq * x jq + b ip) →
      (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
        -∑ ip, ∑ jq, A ip jq * (x₂ jq - x₁ jq) * (x₂ ip - x₁ ip) ∧
      ((∀ v : N.Flow, 0 ≤ ∑ ip, ∑ jq, A ip jq * v jq * v ip) → l₁ < l₂ →
        N.G1 g0 x₂ ≤ N.G1 g0 x₁) := by
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => l) x ip = τ x ip + l * g0 ip := by
    intro l x ip
    simp [Inst.pricedCost, Inst.single]
  -- equal priced costs on all paths of a commodity
  have heq : ∀ (l : ℝ) (x : N.Flow), x ∈ N.WE1 τ g0 l → (∀ ip, 0 < x ip) →
      ∀ i (p q : N.P i), τ x ⟨i, p⟩ + l * g0 ⟨i, p⟩ = τ x ⟨i, q⟩ + l * g0 ⟨i, q⟩ := by
    intro l x hx hp i p q
    have a := hx.2 i p q (hp _)
    have b := hx.2 i q p (hp _)
    rw [hc, hc] at a b
    linarith
  have key : ∑ ip, ((τ x₂ ip + l₂ * g0 ip) - (τ x₁ ip + l₁ * g0 ip)) * (x₂ ip - x₁ ip) = 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨p0⟩ := (inferInstance : Nonempty (N.P i))
    have h1 : ∀ p : N.P i, ((τ x₂ ⟨i, p⟩ + l₂ * g0 ⟨i, p⟩) - (τ x₁ ⟨i, p⟩ + l₁ * g0 ⟨i, p⟩)) =
        ((τ x₂ ⟨i, p0⟩ + l₂ * g0 ⟨i, p0⟩) - (τ x₁ ⟨i, p0⟩ + l₁ * g0 ⟨i, p0⟩)) := by
      intro p
      rw [heq l₂ x₂ hx₂ hp₂ i p p0, heq l₁ x₁ hx₁ hp₁ i p p0]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx₂.1.2 i, hx₁.1.2 i, sub_self, mul_zero]
  have hid : (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
      -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) := by
    have e : ∑ ip, ((τ x₂ ip + l₂ * g0 ip) - (τ x₁ ip + l₁ * g0 ip)) * (x₂ ip - x₁ ip) =
        ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) +
          (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) := by
      simp only [Inst.G1, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ip _ => ?_
      ring
    rw [e] at key
    linarith
  refine ⟨hid, fun A b hτ => ?_⟩
  have hA : ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) =
      ∑ ip, ∑ jq, A ip jq * (x₂ jq - x₁ jq) * (x₂ ip - x₁ ip) := by
    refine Finset.sum_congr rfl fun ip _ => ?_
    rw [hτ, hτ, ← Finset.sum_mul]
    congr 1
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun jq _ => ?_
    ring
  refine ⟨by rw [hid, hA], fun hpsd hl => ?_⟩
  have h0 := hpsd (fun ip => x₂ ip - x₁ ip)
  have h1 : (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) ≤ 0 := by
    rw [hid, hA]; linarith
  by_contra hcon
  push Not at hcon
  have : 0 < (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) :=
    mul_pos (by linarith) (by linarith)
  linarith

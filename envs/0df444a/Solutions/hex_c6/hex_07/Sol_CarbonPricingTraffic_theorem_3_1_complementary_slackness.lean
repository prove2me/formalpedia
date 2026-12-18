-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_1_complementary_slackness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:18:52.778685+00:00
-- url     : https://prove2.me/submissions/a5acca2c-a4e9-473e-ad64-5fe8bb905d5a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (lam : J → ℝ) (μ : N.I → ℝ) (u : N.Flow)
    (hu : u ∈ N.feasible)
    (hdual : ∀ (i : N.I) (p : N.P i), -∑ j, g j u ⟨i, p⟩ * lam j + μ i ≤ τ u ⟨i, p⟩)
    (htight : ∀ (i : N.I) (p : N.P i), 0 < u ⟨i, p⟩ →
      -∑ j, g j u ⟨i, p⟩ * lam j + μ i = τ u ⟨i, p⟩) :
    (∀ (i : N.I) (p : N.P i), μ i ≤ Inst.pricedCost τ g lam u ⟨i, p⟩) ∧
    (∀ (i : N.I) (p : N.P i), 0 < u ⟨i, p⟩ → Inst.pricedCost τ g lam u ⟨i, p⟩ = μ i) ∧
    u ∈ N.WE τ g lam := by
  have hc : ∀ (i : N.I) (p : N.P i), Inst.pricedCost τ g lam u ⟨i, p⟩ =
      τ u ⟨i, p⟩ + ∑ j, g j u ⟨i, p⟩ * lam j := fun i p => by
    show τ u ⟨i, p⟩ + ∑ j, lam j * g j u ⟨i, p⟩ = _
    rw [Finset.sum_congr rfl fun j _ => mul_comm (lam j) (g j u ⟨i, p⟩)]
  have h1 : ∀ (i : N.I) (p : N.P i), μ i ≤ Inst.pricedCost τ g lam u ⟨i, p⟩ := fun i p => by
    rw [hc]; linarith [hdual i p]
  have h2 : ∀ (i : N.I) (p : N.P i), 0 < u ⟨i, p⟩ → Inst.pricedCost τ g lam u ⟨i, p⟩ = μ i :=
    fun i p hp => by rw [hc]; linarith [htight i p hp]
  exact ⟨h1, h2, hu, fun i p q hp => by rw [h2 i p hp]; exact h1 i q⟩

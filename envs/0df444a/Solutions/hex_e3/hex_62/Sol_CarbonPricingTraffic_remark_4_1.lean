-- Prove2me | solution 1 for CarbonPricingTraffic.remark_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:46:27.937486+00:00
-- url     : https://prove2.me/submissions/d747f341-cdd7-4dfd-9905-bb93b65ea515

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) (α₁ • w))
    (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) (α₂ • w)) :
    ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₂ ≤
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₁ ∧ Φ x₁ ≤ Φ x₂ := by
  set gw : N.Path → ℝ := fun ip => ∑ j, w j * g0 j ip with hgw
  have hgw0 : ∀ ip, 0 ≤ gw ip := fun ip => Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hg0 j ip)
  have hc : ∀ α : ℝ, Inst.pricedCost τ (Inst.constExt g0) (α • w) =
      Inst.pricedCost τ (N.single gw) (fun _ => α) := by
    intro α
    funext x ip
    simp only [Inst.pricedCost, Inst.constExt, Inst.single, Pi.smul_apply, smul_eq_mul,
      Fintype.univ_unit, Finset.sum_singleton, gw, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hWE : ∀ α : ℝ, N.WE τ (Inst.constExt g0) (α • w) = N.WE1 τ gw α := by
    intro α
    simp only [Inst.WE1, Inst.WE, hc]
  have hG : ∀ x : N.Flow, ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x = N.G1 gw x := by
    intro x
    simp only [Inst.totalExt, Inst.constExt, Inst.G1, gw, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hWE] at hx₁ hx₂
  rw [hG, hG]
  exact lemma_4_1 N τ Φ hΦ gw hgw0 α₁ α₂ hα₁ hα x₁ x₂ hx₁ hx₂

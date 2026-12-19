-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_3_1_weighted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:23:36.202517+00:00
-- url     : https://prove2.me/submissions/e4567c35-369a-443c-b724-82c79ae97b28

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold
import Theorems.hex_17.hex_8c.Thm_CarbonPricingTraffic_corollary_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    let gw : N.Path → ℝ := fun ip => ∑ j, w j * g0 j ip
    (∀ t : ℝ, N.WE τ (Inst.constExt g0) (t • w) = N.WE1 τ gw t) ∧
    (∀ x : N.Flow, N.G1 gw x = ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x) ∧
    ∀ t : ℝ, 0 ≤ t → (∀ i, Inst.cor31Term τ gw i < t) →
      ∀ x ∈ N.WE τ (Inst.constExt g0) (t • w), ∀ y ∈ N.feasible,
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤
          ∑ j, w j * Inst.totalExt (Inst.constExt g0) j y := by
  intro gw
  have h1 : ∀ t : ℝ, N.WE τ (Inst.constExt g0) (t • w) = N.WE1 τ gw t := by
    intro t
    have hc : Inst.pricedCost τ (Inst.constExt g0) (t • w) =
        Inst.pricedCost τ (N.single gw) (fun _ => t) := by
      funext x ip
      simp only [Inst.pricedCost, Inst.constExt, Inst.single, gw, Finset.univ_unique,
        Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold Inst.WE1 Inst.WE
    rw [hc]
  have h2 : ∀ x : N.Flow, N.G1 gw x = ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x := by
    intro x
    simp only [Inst.G1, Inst.totalExt, Inst.constExt, gw, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring
  have hgw : ∀ ip, 0 ≤ gw ip := fun ip =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hg0 j ip)
  refine ⟨h1, h2, fun t ht hT x hx y hy => ?_⟩
  have := (corollary_3_1 N τ hτ gw hgw).2 t ht hT x (by rw [← h1]; exact hx) y hy
  rwa [h2, h2] at this

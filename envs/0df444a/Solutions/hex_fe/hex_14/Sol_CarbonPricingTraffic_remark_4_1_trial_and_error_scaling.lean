-- Prove2me | solution 1 for CarbonPricingTraffic.remark_4_1_trial_and_error_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:43:36.355987+00:00
-- url     : https://prove2.me/submissions/d0a71a59-fe0e-4a15-94a1-9af09e085e1f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8a.hex_1f.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (w : J → ℝ) (b α : ℝ) (hα : 0 < α)
    (hαK : α * ∑ ip, (∑ j, w j * g j ip) ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE τ (Inst.constExt g) (t • w))
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE τ (Inst.constExt g) (t • w),
      ∑ j, w j * Inst.totalExt (Inst.constExt g) j y ≤ b} m)
    (s : ℕ → ℝ) (h0 : s 0 = 0)
    (hstep : ∀ k, s (k + 1) =
      max 0 (s k + α * (∑ j, w j * Inst.totalExt (Inst.constExt g) j (xs (s k)) - b))) :
    Monotone s ∧ (∀ k, s k ≤ m) ∧ Filter.Tendsto s Filter.atTop (nhds m) := by
  set gw : N.Path → ℝ := fun ip => ∑ j, w j * g j ip with hgw
  have hred : ∀ t : ℝ, N.WE τ (Inst.constExt g) (t • w) = N.WE1 τ gw t := by
    intro t
    have hc : Inst.pricedCost τ (Inst.constExt g) (t • w) =
        Inst.pricedCost τ (N.single gw) (fun _ => t) := by
      funext x ip
      simp only [Inst.pricedCost, Inst.constExt, Inst.single, gw, Finset.univ_unique,
        Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold Inst.WE1 Inst.WE
    rw [hc]
  have hG : ∀ x : N.Flow, ∑ j, w j * Inst.totalExt (Inst.constExt g) j x = N.G1 gw x := by
    intro x
    simp only [Inst.G1, Inst.totalExt, Inst.constExt, gw, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun j _ => by ring
  have hset : {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE τ (Inst.constExt g) (t • w),
      ∑ j, w j * Inst.totalExt (Inst.constExt g) j y ≤ b} =
      {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ gw t, N.G1 gw y ≤ b} := by
    ext t
    simp only [Set.mem_ofPred_eq, hred, hG]
  rw [hset] at hm
  exact section_7_trial_and_error_pricing N τ μ hμ hsm gw b α hα hαK xs
    (fun t ht => by rw [← hred]; exact hxs t ht) m hm s h0 (fun k => by rw [hstep k, hG])

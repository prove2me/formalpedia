-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_polynomial_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:54:34.951141+00:00
-- url     : https://prove2.me/submissions/724b0deb-6bb5-4800-9e2f-23128e63e7e6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_92.hex_6f.Thm_CarbonPricingTraffic_corollary_3_2
import Theorems.hex_03.hex_1d.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_smooth

open CarbonPricingTraffic in
theorem solution (d : ℝ) (hd : 0 ≤ d) :
    implementabilityFactor (fun N c => ∃ (E : Type) (_ : Fintype E) (δ : E → N.Path → ℝ)
        (K : Finset ℝ) (a : ℝ → E → ℝ), (∀ e k, 0 ≤ δ e k) ∧ (∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) ∧
        (∀ κ e, 0 ≤ a κ e) ∧
        c = fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) ≤
      smoothnessBound (fun N c => ∃ (E : Type) (_ : Fintype E) (δ : E → N.Path → ℝ)
        (K : Finset ℝ) (a : ℝ → E → ℝ), (∀ e k, 0 ≤ δ e k) ∧ (∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) ∧
        (∀ κ e, 0 ≤ a κ e) ∧
        c = fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) ∧
    smoothnessBound (fun N c => ∃ (E : Type) (_ : Fintype E) (δ : E → N.Path → ℝ)
        (K : Finset ℝ) (a : ℝ → E → ℝ), (∀ e k, 0 ≤ δ e k) ∧ (∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) ∧
        (∀ κ e, 0 ≤ a κ e) ∧
        c = fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) ≤
      ENNReal.ofReal (1 / (1 - betaFn d)) := by
  have hR : smoothnessBound (fun N c => ∃ (E : Type) (_ : Fintype E) (δ : E → N.Path → ℝ)
        (K : Finset ℝ) (a : ℝ → E → ℝ), (∀ e k, 0 ≤ δ e k) ∧ (∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) ∧
        (∀ κ e, 0 ≤ a κ e) ∧
        c = fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) ≤
      ENNReal.ofReal (1 / (1 - betaFn d)) := by
    unfold smoothnessBound
    refine iSup_le fun N => iSup_le fun c => iSup_le fun hc => ?_
    obtain ⟨E, hE, δ, K, a, hδ, hK, ha, rfl⟩ := hc
    have hsm := corollary_4_3_polynomial_smooth N δ hδ K d hd hK a ha
    exact iInf_le_of_le 1 (iInf_le_of_le (betaFn d) (iInf_le_of_le hsm le_rfl))
  refine ⟨corollary_3_2 _ ?_, hR⟩
  rintro N c ⟨E, hE, δ, K, a, hδ, hK, ha, rfl⟩
  have hsm := corollary_4_3_polynomial_smooth N δ hδ K d hd hK a ha
  refine ⟨Continuous.continuousOn (continuous_pi fun k => ?_), hsm.2.2.2.1⟩
  refine continuous_finsetSum _ fun κ hκ => continuous_finsetSum _ fun e _ => ?_
  refine continuous_const.mul (continuous_const.mul ?_)
  exact (Real.continuous_rpow_const (hK κ hκ).1).comp
    (continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l))

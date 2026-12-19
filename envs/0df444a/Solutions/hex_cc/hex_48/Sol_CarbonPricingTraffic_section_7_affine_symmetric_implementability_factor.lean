-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_symmetric_implementability_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:42:40.111581+00:00
-- url     : https://prove2.me/submissions/0fc91698-0d03-46d1-87f7-573abf21738a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_cd.hex_52.Thm_CarbonPricingTraffic_section_3_2_beta_bound
import Theorems.hex_8b.hex_ac.Thm_CarbonPricingTraffic_section_7_affine_symmetric_carbon_poa

open CarbonPricingTraffic in
theorem solution :
    let C : FunctionClass := fun N c =>
      ∃ (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ), (∀ p q, A p q = A q p) ∧
        (∀ z : N.Flow, 0 ≤ ∑ p, z p * ∑ q, A p q * z q) ∧ (∀ p, 0 ≤ b p) ∧
        (∀ x ∈ N.feasible, ∀ p, 0 ≤ c x p) ∧ c = fun x p => ∑ q, A p q * x q + b p
    IsContinuousClass C ∧ implementabilityFactor C ≤ smoothnessBound C ∧
      smoothnessBound C ≤ ENNReal.ofReal (4 / 3) := by
  intro C
  have hC : IsContinuousClass C := by
    intro N c hc
    obtain ⟨A, b, -, -, -, hnn, rfl⟩ := hc
    exact ⟨(by fun_prop : Continuous fun (x : N.Flow) p => ∑ q, A p q * x q + b p).continuousOn,
      hnn⟩
  have hβ : ∀ (N : Inst) (c : N.Flow → N.Flow), C N c → ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      ∑ ip, (c x ip - c y ip) * y ip ≤ 1 / 4 * ∑ ip, c x ip * x ip := by
    intro N c hc x hx y hy
    obtain ⟨A, b, hsym, hpsd, hb, -, rfl⟩ := hc
    exact (section_7_affine_symmetric_carbon_poa N A b (fun _ => 0) hsym hpsd hb
      (fun _ => le_rfl) 0 le_rfl).1 x y hx.1 hy.1
  obtain ⟨-, h1, h2⟩ := section_3_2_beta_bound C hC (1 / 4) (by norm_num) (by norm_num) hβ
  refine ⟨hC, h1, ?_⟩
  have : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  rw [this] at h2
  exact h2

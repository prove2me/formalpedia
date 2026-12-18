-- Prove2me | solution 1 for CarbonPricingTraffic.section_3_2_beta_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:06:02.204429+00:00
-- url     : https://prove2.me/submissions/a571b12a-e554-46af-a1fd-eba32b8ac768

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_92.hex_6f.Thm_CarbonPricingTraffic_corollary_3_2

open CarbonPricingTraffic in
theorem solution (C : FunctionClass) (hC : IsContinuousClass C) (b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hβ : ∀ (N : Inst) (c : N.Flow → N.Flow), C N c → ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      ∑ ip, (c x ip - c y ip) * y ip ≤ b * ∑ ip, c x ip * x ip) :
    (∀ (N : Inst) (c : N.Flow → N.Flow), C N c → IsSmooth N c 1 b) ∧
      implementabilityFactor C ≤ smoothnessBound C ∧
      smoothnessBound C ≤ ENNReal.ofReal (1 / (1 - b)) := by
  have hsm : ∀ (N : Inst) (c : N.Flow → N.Flow), C N c → IsSmooth N c 1 b := by
    intro N c hc
    refine ⟨one_pos, hb0, hb1, (hC N c hc).2, fun x hx y hy => ?_⟩
    have h := hβ N c hc x hx y hy
    have e : ∑ ip, (c x ip - c y ip) * y ip = ∑ ip, c x ip * y ip - ∑ ip, c y ip * y ip := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e] at h
    linarith
  refine ⟨hsm, corollary_3_2 C hC, ?_⟩
  unfold smoothnessBound
  refine iSup_le fun N => iSup_le fun c => iSup_le fun hc => ?_
  exact iInf_le_of_le 1 (iInf_le_of_le b (iInf_le_of_le (hsm N c hc) le_rfl))

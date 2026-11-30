-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.muK_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:58:38.437067+00:00
-- url     : https://prove2.me/submissions/d25cf205-e2ed-49bb-9bb8-f8ea34e033c4

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Theorems.hex_81.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_muK_univ_ne_zero
import Theorems.hex_ea.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_muK_univ_ne_top
import Theorems.hex_2f.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_S7_muK_rightInvariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
theorem _root_.solution (ε : Fin n → Bool) : Measure.map (fun x : KG ε => x⁻¹) (muK ε) = muK ε := by
  haveI := muK_rightInvariant ε
  set ν := Measure.map (fun x : KG ε => x⁻¹) (muK ε) with hν
  haveI : ν.IsMulLeftInvariant := by
    change (muK ε).inv.IsMulLeftInvariant
    infer_instance
  haveI : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have e := Measure.isMulInvariant_eq_smul_of_compactSpace ν (muK ε)
  have huniv : ν Set.univ = muK ε Set.univ := by
    rw [hν, Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ]
  rw [e] at huniv
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at huniv
  have hc : (ν.haarScalarFactor (muK ε) : ℝ≥0∞) = 1 := by
    have h2 := congrArg (· / muK ε Set.univ) huniv
    rwa [ENNReal.mul_div_cancel_right (muK_univ_ne_zero ε) (muK_univ_ne_top ε),
      ENNReal.div_self (muK_univ_ne_zero ε) (muK_univ_ne_top ε)] at h2
  have hc' : ν.haarScalarFactor (muK ε) = 1 := by exact_mod_cast hc
  rw [e, hc', one_smul]
end ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability

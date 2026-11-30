-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.kschur_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:17:09.956028+00:00
-- url     : https://prove2.me/submissions/02250d40-dbb3-4a75-8ca4-27dad29767e9

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Theorems.hex_9f.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_schur
import Theorems.hex_41.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_integrable_conj
import Theorems.hex_34.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_int_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open CompactHaarProbability
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (v : T.V) :
    ((Module.finrank ℂ T.V : ℝ) : ℂ) •
        ∫ k, T.op k * (innerSL ℂ v).smulRight v * T.op k⁻¹ ∂(dk ε) =
      ((‖v‖ ^ 2 : ℝ) : ℂ) • (1 : T.V →L[ℂ] T.V) := by
  set P : T.V →L[ℂ] T.V := (innerSL ℂ v).smulRight v with hP
  set I := ∫ k, T.op k * P * T.op k⁻¹ ∂(dk ε) with hI
  have hcomm : ∀ k, T.op k * I = I * T.op k := by
    intro k
    have h := int_conj T P k
    calc T.op k * I = T.op k * I * (T.op k⁻¹ * T.op k) := by rw [op_inv_mul, mul_one]
      _ = (T.op k * I * T.op k⁻¹) * T.op k := by simp only [mul_assoc]
      _ = I * T.op k := by rw [h]
  obtain ⟨c, hc⟩ := schur T I hcomm
  let tr : (T.V →L[ℂ] T.V) →ₗ[ℂ] ℂ := (LinearMap.trace ℂ T.V).comp (ContinuousLinearMap.coeLM ℂ)
  let trL : (T.V →L[ℂ] T.V) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap tr
  have htr : ∀ A : T.V →L[ℂ] T.V, trL A = LinearMap.trace ℂ T.V (A : T.V →ₗ[ℂ] T.V) := fun A => rfl
  have hconj : ∀ k : KG ε, trL (T.op k * P * T.op k⁻¹) = trL P := by
    intro k
    rw [htr, htr, ContinuousLinearMap.coe_mul, ContinuousLinearMap.coe_mul, mul_assoc,
      LinearMap.trace_mul_comm, mul_assoc, ← ContinuousLinearMap.coe_mul, op_inv_mul]
    simp
  have htrP : trL P = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [htr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ T.V)]
    simp only [ContinuousLinearMap.coe_coe, hP, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_right]
    rw [OrthonormalBasis.sum_inner_mul_inner, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hItr : trL I = trL P := by
    rw [hI, ← ContinuousLinearMap.integral_comp_comm trL (integrable_conj T P)]
    simp_rw [hconj]
    rw [integral_const]
    simp
  have htr1 : trL (c • (1 : T.V →L[ℂ] T.V)) = c * (Module.finrank ℂ T.V : ℂ) := by
    rw [map_smul, htr]
    simp [LinearMap.trace_one]
  rw [hc, htr1, htrP] at hItr
  have key : ((Module.finrank ℂ T.V : ℝ) : ℂ) * c = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hItr]
    push_cast
    ring
  rw [hc, smul_smul, key]
end ReciprocityTheory.ChartRestriction.DS

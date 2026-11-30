-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.adjB_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:53:56.198245+00:00
-- url     : https://prove2.me/submissions/128539cf-c846-4595-8aeb-cf7facaa6aad

import Definitions.hex_7f.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjA
import Definitions.hex_e7.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDTensKStable
import Definitions.hex_49.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjB
import Theorems.hex_f4.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_adjSg_mul_self
import Theorems.hex_42.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_adjSign_eq_adjSg
import Theorems.hex_6a.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_adjR_inv
import Theorems.hex_f3.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_adjB_tensF_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_00.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_adjA_single_mem
import Theorems.hex_d5.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_tensV_coord
import Theorems.hex_57.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_tensVd_coord
import Theorems.hex_9e.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_tset_mem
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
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
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) (hU : IsInfUnitary ε E) {M : Submodule ℂ D} (hME : ∀ a b, ∀ v ∈ M, E a b v ∈ M)
    {ps : (Fin n → D) →ₗ[ℂ] D} (hps2 : ∀ a b, ∀ f ∈ tensSub M, ps (tensF dual E a b f) = E a b (ps f))
    {x : D} {u : Fin n → D} (h : adjR ε M ps x u) (a b : Fin n) :
    adjR ε M ps (E a b x) (tensF dual E a b u) := by
  classical
  refine ⟨adjB_tensF_mem dual hME h.1 a b, fun c y hy => ?_⟩
  have hsc : ∀ d, (Pi.single c y : Fin n → D) d ∈ M := tset_mem.1 (adjA_single_mem c hy)
  have e1 := adjSg_mul_self ε c
  rw [hU a b x, ← hps2 b a _ (adjA_single_mem c hy), adjSign_eq_adjSg]
  cases dual
  · have hT : tensF false E b a (Pi.single c y) =
        Pi.single c (E b a y) + Pi.single b ((Pi.single c y : Fin n → D) a) := by
      funext d
      simp only [tensF, cond_false, tensV_coord, Pi.add_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rw [hT, map_add, inner_add_right, adjR_inv h c (hME b a y hy), adjR_inv h b (hsc a)]
    simp only [tensF, cond_false, tensV_coord, inner_add_left, hU a b (u c) y, adjSign_eq_adjSg]
    by_cases hca : c = a
    · subst hca
      have e2 := adjSg_mul_self ε b
      simp only [Pi.single_eq_same, if_true]
      linear_combination (-(adjSg ε c * adjSg ε b * inner ℂ (u c) (E b c y)) -
        inner ℂ (u b) y * adjSg ε b * adjSg ε b) * e1 + (-inner ℂ (u b) y) * e2
    · have hac : a ≠ c := Ne.symm hca
      simp only [hca, if_false, inner_zero_left, inner_zero_right, add_zero, mul_zero, Pi.single_apply, hac]
      linear_combination (-(adjSg ε a * adjSg ε b * inner ℂ (u c) (E b a y))) * e1
  · have hT : tensF true E b a (Pi.single c y) =
        Pi.single c (E b a y) - Pi.single a ((Pi.single c y : Fin n → D) b) := by
      funext d
      simp only [tensF, cond_true, tensVd_coord, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rw [hT, map_sub, inner_sub_right, adjR_inv h c (hME b a y hy), adjR_inv h a (hsc b)]
    simp only [tensF, cond_true, tensVd_coord, inner_sub_left, hU a b (u c) y, adjSign_eq_adjSg]
    by_cases hcb : c = b
    · subst hcb
      have e2 := adjSg_mul_self ε a
      simp only [Pi.single_eq_same, if_true]
      linear_combination (-(adjSg ε a * adjSg ε c * inner ℂ (u c) (E c a y)) +
        inner ℂ (u a) y * adjSg ε a * adjSg ε a) * e1 + (inner ℂ (u a) y) * e2
    · have hbc : b ≠ c := Ne.symm hcb
      simp only [hcb, if_false, inner_zero_left, inner_zero_right, sub_zero, mul_zero, Pi.single_apply, hbc]
      linear_combination (-(adjSg ε a * adjSg ε b * inner ℂ (u c) (E b a y))) * e1
end ReciprocityTheory.ChartRestriction.DS

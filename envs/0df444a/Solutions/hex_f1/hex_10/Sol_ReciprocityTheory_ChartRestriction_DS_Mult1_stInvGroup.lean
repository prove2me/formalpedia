-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.stInvGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:48:14.607649+00:00
-- url     : https://prove2.me/submissions/672de669-9c75-4ac5-ac57-2083758c3853

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_3f.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupB
import Definitions.hex_91.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_frame_conjugation_fixes_point
import Theorems.hex_04.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_gbar
import Theorems.hex_5d.hex_71.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_inv
import Theorems.hex_97.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_mem_GV
import Theorems.hex_57.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_mem_N
import Theorems.hex_5d.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_mem_UU
import Theorems.hex_63.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_mem_UW
import Theorems.hex_12.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_mul
import Theorems.hex_92.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_map_invol_eq
import Theorems.hex_87.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_measurable_invM
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (h : UnitaryGroupStructuralFacts) : StInvGroup := by
  obtain ⟨hB2, -, -, -, hUWb, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHU, hHI, -, hCG, hCN, hCW, -⟩ := hB2
  intro k r Wp _ _ _ D X _ _ γ hγ
  have hG := hCG k r
  have hEG : embWb k r γ ∈ GV k r := by
    have hmem : embWb k r γ ∈ UWb k r := by rw [(hUWb k r).1]; exact ⟨γ, hγ.1, rfl⟩
    exact hmem.1
  have hE := hG.unit _ hEG
  have hz := InvGrp.frame_conjugation_fixes_point hG hEG D.z D.T_pos hγ.2
  let gb : Mt k r → Mt k r := fun x i j => gbar k r γ (Matrix.of x) i j
  have hgb : Continuous gb := by
    simp only [gb, gbar]; fun_prop
  have hff : ∀ x, gb (gb x) = x := by
    intro x; funext i j
    change gbar k r γ (gbar k r γ (Matrix.of x)) i j = x i j
    rw [InvGrp.gbar_gbar hE]; rfl
  have hl : ∀ U : Set (Mat k r), (∀ a ∈ U, gbar k r γ a ∈ U) →
      ∀ a ∈ U, ∃ b ∈ U, ∀ x, lmulM a (gb x) = gb (lmulM b x) := by
    intro U hU a ha
    refine ⟨gbar k r γ a, hU a ha, fun x => ?_⟩
    funext i j
    change (a * gbar k r γ (Matrix.of x)) i j = gbar k r γ (gbar k r γ a * Matrix.of x) i j
    rw [InvGrp.gbar_mul hE, InvGrp.gbar_gbar hE]
  have hG1 : ∀ g ∈ GV k r, gbar k r γ g ∈ GV k r := InvGrp.gbar_mem_GV hG hEG
  have hN1 : ∀ m ∈ Nset k r, gbar k r γ m ∈ Nset k r := InvGrp.gbar_mem_N hG hEG
  have hW1 : ∀ h ∈ UWset k r D.z, gbar k r γ h ∈ UWset k r D.z := InvGrp.gbar_mem_UW hG hEG D.z hz
  have hmapG : D.μG.map gb = D.μG :=
    InvGrp.map_invol_eq hHU hG D.haarG gb hgb hff (fun x hx => hG1 _ hx) (hl _ hG1)
  refine ⟨hG1, hN1, hW1, InvGrp.gbar_mem_UU hG hEG D.z hz, ?_, ?_, ?_, ?_, ?_⟩
  · intro g _ g' _
    unfold th
    rw [InvGrp.gbar_mul hE, Matrix.mul_inv_rev]
  · intro g hg
    unfold th
    rw [InvGrp.gbar_inv hE _ (hG.unit _ (hG1 g hg)), InvGrp.gbar_gbar hE]
    exact Matrix.nonsing_inv_nonsing_inv g (hG.unit g hg)
  · have hth : (fun x : Mt k r => fun i j => th k r γ (Matrix.of x) i j) = invM ∘ gb := by
      funext x; rfl
    rw [hth, ← Measure.map_map InvGrp.measurable_invM hgb.measurable, hmapG, hHI k r (GV k r) D.μG hG D.haarG]
  · exact InvGrp.map_invol_eq hHU (hCN k r) D.haarN gb hgb hff (fun x hx => hN1 _ hx) (hl _ hN1)
  · exact InvGrp.map_invol_eq hHU (hCW k r D.z) D.haarW gb hgb hff (fun x hx => hW1 _ hx) (hl _ hW1)
end ReciprocityTheory.ChartRestriction.DS.Mult1

-- Prove2me | solution 1 for Tw.VacLoc.exists_schr_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:19:21.165858+00:00
-- url     : https://prove2.me/submissions/79a66f12-aa4b-4bd9-808f-de04bc82968d

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0b.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_IsLocallyConstantHeisenbergLatticeVacuumFunction
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_8c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharacterCocycleTrivialNearZeroStatement
import Definitions.hex_6f.hex_6e.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsSubgroupSymplecticAnnihilatorLocalField
import Definitions.hex_8f.hex_51.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsSchwartzBruhatSchroedingerFixedLocalField
import Definitions.hex_97.hex_62.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_d2.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsSchroedingerEigenvectorCompactCocycle
import Theorems.hex_27.hex_fc.Thm_Tw_VacLoc_exists_twisted_sum_ne_zero
import Theorems.hex_36.hex_14.Thm_Tw_VacLoc_avg_fixed
import Theorems.hex_6a.hex_a1.Thm_Tw_VacLoc_schr_neg_schr
import Theorems.hex_66.hex_90.Thm_Tw_VacLoc_schr_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_T_continuous_character_cocycle_trivial_near_zero
import Theorems.hex_fe.hex_8f.Thm_GlobalTheory_WeilM_schr_schr
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_a0.hex_4c.Thm_Tw_HeisLatVac_lc_exists_open_ker
import Theorems.hex_0f.hex_77.Thm_Tw_SchrSBFin_schr_mem_SB
import Theorems.hex_7f.hex_53.Thm_Tw_SchrTestVec_exists_fixed
import Theorems.hex_4f.hex_09.Thm_Tw_SympDualNbhd_exists_dual_nbhd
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
open Tw Tw.VacLoc
open _root_.GlobalTheory
open GlobalTheory.WeilM
set_option maxHeartbeats 1000000
namespace Tw.VacLoc
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (ψ : AddChar (Fv F v) ℂ), Continuous ψ → ψ ≠ 1 →
    ∀ {κ M : Type} [Fintype κ] [Fintype M] (u : M → (κ → Fv F v) × (κ → Fv F v))
      (χ : (M → v.adicCompletionIntegers F) → ℂ), Continuous χ →
      (∀ a : M → v.adicCompletionIntegers F, ∑ m, (a m : Fv F v) • u m = 0 → χ a = 1) →
      (∀ a b : M → v.adicCompletionIntegers F, χ (a + b) = χ a * χ b *
        ψ (-(⅟(2 : Fv F v) * ((∑ m, (a m : Fv F v) • u m).1 ⬝ᵥ (∑ m, (b m : Fv F v) • u m).2 -
          (∑ m, (b m : Fv F v) • u m).1 ⬝ᵥ (∑ m, (a m : Fv F v) • u m).2)))) →
      ∃ φ ∈ GlobalTheory.WeilM.SB (κ → Fv F v), φ ≠ 0 ∧
        ∀ a : M → v.adicCompletionIntegers F, GlobalTheory.WeilM.schr ψ (∑ m, (a m : Fv F v) • u m) φ = χ a • φ := by
  intro F _ _ v ψ hψc hψ1 κ M _ _ u χ hχc hker hco
  haveI := GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F v
  let lamH : (M → v.adicCompletionIntegers F) →+ (κ → Fv F v) × (κ → Fv F v) :=
    { toFun := fun a => ∑ m, (a m : Fv F v) • u m
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib] }
  have hlamc : Continuous lamH := by
    show Continuous fun a : M → v.adicCompletionIntegers F => ∑ m, (a m : Fv F v) • u m
    exact continuous_finset_sum _ fun m _ => by fun_prop
  have hχ0 : χ 0 = 1 := hker 0 (by simp)
  have hco' : ∀ a b, χ (a + b) = χ a * χ b *
      (ψ (⅟(2 : Fv F v) * ((lamH a).1 ⬝ᵥ (lamH b).2 - (lamH b).1 ⬝ᵥ (lamH a).2)))⁻¹ := fun a b => by
    rw [← AddChar.map_neg_eq_inv]; exact hco a b
  have hχne : ∀ a, χ a ≠ 0 := by
    intro a h
    have := hco a (-a)
    rw [add_neg_cancel, hχ0, h, zero_mul, zero_mul] at this
    exact one_ne_zero this

  let ε : (κ → Fv F v) × (κ → Fv F v) → (κ → Fv F v) × (κ → Fv F v) → ℂ :=
    fun x y => ψ (-(⅟(2 : Fv F v) * (x.1 ⬝ᵥ y.2 - y.1 ⬝ᵥ x.2)))
  have hε0 : ∀ x, ε x 0 = 1 := fun x => by simp [ε]
  obtain ⟨U₀, hU₀⟩ := Tw.HeisLatVac.lc_exists_open_ker ψ hψc
  have hεN : ∃ N ∈ nhds (0 : (κ → Fv F v) × (κ → Fv F v)), ∀ x ∈ N, ∀ y ∈ N, ε x y = 1 := by
    have hcont : Continuous fun p : ((κ → Fv F v) × (κ → Fv F v)) × ((κ → Fv F v) × (κ → Fv F v)) =>
        -(⅟(2 : Fv F v) * (p.1.1 ⬝ᵥ p.2.2 - p.2.1 ⬝ᵥ p.1.2)) :=
      (continuous_const.mul ((continuous_fst.fst.dotProduct continuous_snd.snd).sub
        (continuous_snd.fst.dotProduct continuous_fst.snd))).neg
    have hmem := (U₀.isOpen.preimage hcont).mem_nhds (x := ((0 : (κ → Fv F v) × (κ → Fv F v)), (0 : (κ → Fv F v) × (κ → Fv F v)))) (by simp)
    rw [nhds_prod_eq] at hmem
    obtain ⟨N, hN, hNN⟩ := Filter.mem_prod_self_iff.mp hmem
    refine ⟨N, hN, fun x hx y hy => ?_⟩
    have h1 := hNN (Set.mk_mem_prod hx hy)
    rw [Set.mem_preimage] at h1
    exact hU₀ _ h1
  obtain ⟨U, hU, hUχ⟩ := GlobalTheory.T.continuous_character_cocycle_trivial_near_zero lamH hlamc ε hεN hε0 χ hχc (fun a h => hker a h) (fun a b => hco a b)
  obtain ⟨φ₁, hφ₁SB, hφ₁0, U', hU', hU'φ⟩ := Tw.SchrTestVec.exists_fixed v ψ hψc (κ := κ)
  obtain ⟨Y, hYsep, N', hN', hN'Y⟩ := Tw.SympDualNbhd.exists_dual_nbhd v ψ hψc hψ1 (U ∩ U') (Filter.inter_mem hU hU')

  let β : (κ → Fv F v) × (κ → Fv F v) → (κ → Fv F v) × (κ → Fv F v) → ℂ :=
    fun w' w => ψ (w'.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ w'.2)
  have hβadd : ∀ w₁ w₂ w, β (w₁ + w₂) w = β w₁ w * β w₂ w := by
    intro w₁ w₂ w
    simp only [β, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, ← AddChar.map_add_eq_mul]
    congr 1; ring
  have hβadd' : ∀ w' w₁ w₂, β w' (w₁ + w₂) = β w' w₁ * β w' w₂ := by
    intro w' w₁ w₂
    simp only [β, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, ← AddChar.map_add_eq_mul]
    congr 1; ring
  have hβ0 : ∀ w, β 0 w = 1 := fun w => by simp [β]
  let Ks : AddSubgroup (M → v.adicCompletionIntegers F) :=
    { carrier := {a | ∀ w ∈ Y, β (lamH a) w = 1}
      zero_mem' := fun w _ => by rw [map_zero]; exact hβ0 w
      add_mem' := fun {a b} ha hb w hw => by rw [map_add, hβadd, ha w hw, hb w hw, one_mul]
      neg_mem' := fun {a} ha w hw => by
        have := hβadd (lamH a) (-(lamH a)) w
        rw [add_neg_cancel, ha w hw, one_mul, hβ0] at this
        show β (lamH (-a)) w = 1
        rw [map_neg]; exact this.symm }
  have hKs : ∀ a, a ∈ Ks ↔ ∀ w ∈ Y, β (lamH a) w = 1 := fun a => Iff.rfl
  have hKsopen : IsOpen (Ks : Set (M → v.adicCompletionIntegers F)) := by
    refine AddSubgroup.isOpen_of_mem_nhds Ks (g := 0) ?_
    have : lamH ⁻¹' N' ∈ nhds (0 : M → v.adicCompletionIntegers F) :=
      hlamc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hN')
    exact Filter.mem_of_superset this fun a ha w hw => hN'Y _ ha w hw
  haveI : Finite ((M → v.adicCompletionIntegers F) ⧸ Ks) := AddSubgroup.quotient_finite_of_isOpen Ks hKsopen
  letI : Fintype ((M → v.adicCompletionIntegers F) ⧸ Ks) := Fintype.ofFinite _
  have hKsUU : ∀ a ∈ Ks, lamH a ∈ U ∩ U' := fun a ha => hYsep _ ha

  let πL : (M → v.adicCompletionIntegers F) → ((κ → Fv F v) → ℂ) →ₗ[ℂ] ((κ → Fv F v) → ℂ) :=
    fun a => (χ a)⁻¹ • schrL ψ (lamH a)
  have hπ : ∀ a φ, πL a φ = (χ a)⁻¹ • schr ψ (lamH a) φ := fun _ _ => rfl
  have hlin : ∀ (w : (κ → Fv F v) × (κ → Fv F v)) (c : ℂ) (f : (κ → Fv F v) → ℂ),
      schr ψ w (c • f) = c • schr ψ w f := fun w c f => (schrL ψ w).map_smul c f
  have hπmul : ∀ a b φ, πL (a + b) φ = πL a (πL b φ) := by
    intro a b φ
    rw [hπ, hπ, hπ, hlin, schr_schr, smul_smul, smul_smul, map_add]
    congr 1
    rw [hco' a b, mul_inv, mul_inv, inv_inv]
  have hconj : ∀ a (w : (κ → Fv F v) × (κ → Fv F v)) φ,
      πL a (schr ψ w φ) = schr ψ w (β (lamH a) w • πL a φ) := by
    intro a w φ
    rw [hπ, hπ, schr_comm ψ (lamH a) w φ, hlin, hlin, smul_comm]
  have hπK : ∀ k ∈ Ks, πL k φ₁ = φ₁ := by
    intro k hk
    rw [hπ, hUχ k (hKsUU k hk).1, hU'φ _ (hKsUU k hk).2, inv_one, one_smul]

  have hper : ∀ {γ : Type} (f : (M → v.adicCompletionIntegers F) → γ),
      (∀ a, ∀ h ∈ Ks, f (a + h) = f a) → ∀ a : M → v.adicCompletionIntegers F, f (Quotient.out (a : (M → v.adicCompletionIntegers F) ⧸ Ks)) = f a := by
    intro γ f hf a
    have h : -a + Quotient.out (a : (M → v.adicCompletionIntegers F) ⧸ Ks) ∈ Ks :=
      QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (a : (M → v.adicCompletionIntegers F) ⧸ Ks)).symm
    rw [show Quotient.out (a : (M → v.adicCompletionIntegers F) ⧸ Ks) =
      a + (-a + Quotient.out (a : (M → v.adicCompletionIntegers F) ⧸ Ks)) by abel]
    exact hf a _ h
  have hβper : ∀ w ∈ Y, ∀ a, ∀ h ∈ Ks, β (lamH (a + h)) w = β (lamH a) w := by
    intro w hw a h hh
    rw [map_add, hβadd, (hKs h).mp hh w hw, mul_one]
  have hout0 : Quotient.out (0 : (M → v.adicCompletionIntegers F) ⧸ Ks) ∈ Ks :=
    (QuotientAddGroup.eq_zero_iff _).mp (QuotientAddGroup.out_eq' 0)
  let θ : Y → AddChar ((M → v.adicCompletionIntegers F) ⧸ Ks) ℂ := fun w =>
    { toFun := fun q => β (lamH (Quotient.out q)) w
      map_zero_eq_one' := (hKs _).mp hout0 w w.2
      map_add_eq_mul' := by
        intro q q'
        induction q using QuotientAddGroup.induction_on with | H a => ?_
        induction q' using QuotientAddGroup.induction_on with | H b => ?_
        rw [← QuotientAddGroup.mk_add, hper (fun a => β (lamH a) w) (hβper w w.2),
          hper (fun a => β (lamH a) w) (hβper w w.2), hper (fun a => β (lamH a) w) (hβper w w.2), map_add, hβadd] }
  have hθ : ∀ w q, θ w q = β (lamH (Quotient.out q)) w := fun _ _ => rfl
  have hθadd : ∀ w w', θ (w + w') = θ w * θ w' := by
    intro w w'
    ext q
    rw [AddChar.mul_apply, hθ, hθ, hθ, AddSubgroup.coe_add, hβadd']
  have hθsep : ∀ q, (∀ w, θ w q = 1) → q = 0 := by
    intro q hq
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    refine (QuotientAddGroup.eq_zero_iff a).mpr ((hKs a).mpr fun w hw => ?_)
    have := hq ⟨w, hw⟩
    rwa [hθ, hper (fun a => β (lamH a) w) (hβper w hw)] at this
  let c : (M → v.adicCompletionIntegers F) ⧸ Ks → ((κ → Fv F v) → ℂ) := fun q => πL (Quotient.out q) φ₁
  have hc0 : c 0 ≠ 0 := by
    show πL (Quotient.out (0 : (M → v.adicCompletionIntegers F) ⧸ Ks)) φ₁ ≠ 0
    rw [hπK _ hout0]; exact hφ₁0
  obtain ⟨w₀, hw₀⟩ := exists_twisted_sum_ne_zero θ hθadd hθsep c hc0
  have hx₀ : ∀ h ∈ Ks, πL h (schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁) = schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁ := by
    intro h hh
    rw [hconj, hπK h hh, (hKs h).mp hh w₀ w₀.2, one_smul]
  have hsum : schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) (∑ q, θ w₀ q • c q) =
      ∑ q : (M → v.adicCompletionIntegers F) ⧸ Ks, πL (Quotient.out q) (schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁) := by
    rw [show schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) (∑ q, θ w₀ q • c q) =
      ∑ q, schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) (θ w₀ q • c q) from map_sum (schrL ψ (w₀ : (κ → Fv F v) × (κ → Fv F v))) _ _]
    exact Finset.sum_congr rfl fun q _ => (hconj _ _ _).symm
  refine ⟨∑ q : (M → v.adicCompletionIntegers F) ⧸ Ks, πL (Quotient.out q) (schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁),
    ?_, ?_, fun a => ?_⟩
  · refine Submodule.sum_mem _ fun q _ => ?_
    rw [hπ]
    exact Submodule.smul_mem _ _ (Tw.SchrSBFin.schr_mem_SB v ψ hψc _ _ (Tw.SchrSBFin.schr_mem_SB v ψ hψc _ _ hφ₁SB))
  · rw [← hsum]
    intro h0
    apply hw₀
    have := congrArg (schr ψ (-(w₀ : (κ → Fv F v) × (κ → Fv F v)))) h0
    rw [schr_neg_schr] at this
    rw [this]
    exact (schrL ψ (-(w₀ : (κ → Fv F v) × (κ → Fv F v)))).map_zero
  · have hinv := avg_fixed Ks πL hπmul _ hx₀ a
    rw [hπ] at hinv
    show schr ψ (lamH a) _ = χ a • _
    calc schr ψ (lamH a) _ = χ a • ((χ a)⁻¹ • schr ψ (lamH a) (∑ q : (M → v.adicCompletionIntegers F) ⧸ Ks,
          πL (Quotient.out q) (schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁))) := by
          rw [smul_smul, mul_inv_cancel₀ (hχne a), one_smul]
      _ = _ := by rw [hinv]
end Tw.VacLoc

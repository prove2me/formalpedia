-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgCOBlock.coBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:35:26.299366+00:00
-- url     : https://prove2.me/submissions/7093656f-c0c9-4f5d-aadd-8e497f4ba032

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_ca.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteTypeAlgebraCommonEigencharacterStatement
import Definitions.hex_74.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansionStatement
import Definitions.hex_76.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CapelliPolynomialPermutationMatchStatement
import Definitions.hex_fb.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SumOfLevelSizesEqStatement
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_3a.hex_ef.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifferenceStatement
import Definitions.hex_83.hex_28.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegreeStatement
import Definitions.hex_a1.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundaryStatement
import Definitions.hex_bb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentationStatement
import Definitions.hex_4d.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightClassBoundaryAndWeightStatement
import Definitions.hex_2a.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FreeAlgebraActionOnSubquotientStatement
import Definitions.hex_ca.hex_dd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LevelWeightSumBoundStatement
import Definitions.hex_62.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SubChar
import Theorems.hex_b0.hex_4e.Thm_GlobalTheory_CompanionTheory_RgCOBlock_L_core
import Theorems.hex_b0.hex_9e.Thm_GlobalTheory_CompanionTheory_RgCOBlock_L_lF
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_a4.hex_b3.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_shift
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_CapelliFreeAction_map_qdet
import Theorems.hex_12.hex_a9.Thm_GlobalTheory_CompanionTheory_RgCOBlock_map_qdet
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_CuspRep_map_qdet
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f9.hex_0c.Thm_GlobalTheory_T_capelli_polynomial_permutation_match
import Theorems.hex_53.hex_9e.Thm_GlobalTheory_T_center_action_commutes_levi_difference
import Theorems.hex_e5.hex_ab.Thm_GlobalTheory_T_free_algebra_action_on_subquotient
import Theorems.hex_e8.hex_77.Thm_GlobalTheory_T_highest_weight_class_boundary_and_weight
import Theorems.hex_1d.hex_9d.Thm_GlobalTheory_T_level_weight_sum_bound
import Theorems.hex_54.hex_f3.Thm_GlobalTheory_T_standard_blocks_level_sum
import Theorems.hex_f1.hex_ed.Thm_GlobalTheory_T_sum_of_level_sizes_eq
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
namespace GlobalTheory.CompanionTheory.RgCOBlock
theorem _root_.solution : InjU → GenCOU → COBlock := by
  intro hI hG n
  refine ⟨3 * (n : ℝ) ^ 2, ?_⟩
  intro ε γ lev V _ _ E hE χ hgap hKU hLF hMin hSC ⟨u, hu0, hu⟩
  have hmono : Monotone lev := hgap.2.1
  obtain ⟨M, hM⟩ : ∃ M, ∀ a, lev a < M :=
    ⟨univ.sup lev + 1, fun a => Nat.lt_succ_of_le (Finset.le_sup (f := lev) (mem_univ a))⟩
  have h : ∑ i, sz lev M i = n := GlobalTheory.T.sum_of_level_sizes_eq n M lev hM
  obtain ⟨hlev, hsum⟩ := GlobalTheory.T.standard_blocks_level_sum n M lev h hmono hM
  set s := stdBlocks (sz lev M) h with hs
  have hinj : ∀ (i : Fin M) (p q : Fin (sz lev M i)), s ⟨i, p⟩ = s ⟨i, q⟩ ↔ p = q := fun i p q => by
    rw [s.injective.eq_iff]; simp
  set dg := (omU ε lev).card with hdg
  set Z := cyc lev E dg with hZ
  set B := bdy lev E dg with hB
  have hZs : ∀ k, ∀ z ∈ Z, lL lev E k z ∈ Z := by
    rintro ⟨p, q⟩ z ⟨h1, h2, h3⟩
    by_cases hpq : lev p = lev q
    · obtain ⟨g1, g2, g3⟩ := (L_lF n lev V E hmono hE z h1).1 p q hpq
      simp only [lL, if_pos hpq]
      exact ⟨g1, g2 _ h2, by rw [← g3, h3, map_zero]⟩
    · simp only [lL, if_neg hpq]
      exact Z.zero_mem
  have hBs : ∀ k, ∀ z ∈ B, lL lev E k z ∈ B := by
    rintro ⟨p, q⟩ _ ⟨w, h1, h2, rfl⟩
    by_cases hpq : lev p = lev q
    · obtain ⟨g1, g2, g3⟩ := (L_lF n lev V E hmono hE w h1).1 p q hpq
      simp only [lL, if_pos hpq]
      exact ⟨_, g1, g2 _ h2, g3.symm⟩
    · simp only [lL, if_neg hpq]
      exact B.zero_mem
  obtain ⟨ρ, hρ⟩ := GlobalTheory.T.free_algebra_action_on_subquotient (Cn n V) (Fin n × Fin n) (lL lev E) Z B hZs hBs
  have hlift : FreeAlgebra.lift ℂ (lL lev E) = evLc lev E := rfl
  rw [hlift] at hρ
  have hzero : ∀ y, (∀ z : Z, evLc lev E y (z : Cn n V) = 0) → ρ y = 0 := fun y hy => by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    obtain ⟨hz, e⟩ := hρ y z
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply]
    rw [e]
    have : (⟨evLc lev E y (z : Cn n V), hz⟩ : Z) = 0 := Subtype.ext (hy z)
    rw [this]; rfl
  have hev : ∀ p q, lev p = lev q → ∀ x : Cn n V, evLc lev E (lt p q) x = lF E p q x := fun p q hpq x => by
    simp [evLc, lt, hpq]
  let Xq : ∀ i : Fin M, Fin (sz lev M i) → Fin (sz lev M i) → Module.End ℂ (Z ⧸ B.comap Z.subtype) :=
    fun i p q => ρ (lt (s ⟨i, p⟩) (s ⟨i, q⟩))
  have hsame : ∀ (i j : Fin M) (p : Fin (sz lev M i)) (q : Fin (sz lev M j)), lev (s ⟨i, p⟩) = lev (s ⟨j, q⟩) ↔ i = j :=
    fun i j p q => by rw [hlev, hlev]; exact Fin.val_inj
  have hGl : ∀ i, GlRel (Xq i) := fun i p q r v => by
    have e := hzero (lt (s ⟨i, p⟩) (s ⟨i, q⟩) * lt (s ⟨i, r⟩) (s ⟨i, v⟩) - lt (s ⟨i, r⟩) (s ⟨i, v⟩) * lt (s ⟨i, p⟩) (s ⟨i, q⟩)
      - ((if q = r then lt (s ⟨i, p⟩) (s ⟨i, v⟩) else 0) - (if v = p then lt (s ⟨i, r⟩) (s ⟨i, q⟩) else 0))) (fun z => by
        have g := (L_lF n lev V E hmono hE z z.2.1).2 (s ⟨i, p⟩) (s ⟨i, q⟩) (s ⟨i, r⟩) (s ⟨i, v⟩) ((hsame _ _ _ _).2 rfl) ((hsame _ _ _ _).2 rfl)
        simp only [hinj] at g
        have hll : ∀ (a b : Fin (sz lev M i)), lev (s ⟨i, a⟩) = lev (s ⟨i, b⟩) := fun a b => (hsame _ _ _ _).2 rfl
        by_cases c1 : q = r <;> by_cases c2 : v = p <;>
          simp only [c1, c2, if_true, if_false, map_sub, map_mul, map_zero, LinearMap.sub_apply, Module.End.mul_apply, hev _ _ (hll _ _), LinearMap.zero_apply] at g ⊢ <;>
          simp [g])
    simp only [map_sub, map_mul] at e
    rw [sub_eq_zero] at e
    simp only [Xq]
    rw [e]
    split_ifs <;> simp
  have hCm : ∀ i j, i ≠ j → ∀ p q r v, Commute (Xq i p q) (Xq j r v) := fun i j hij p q r v => by
    have e := hzero (lt (s ⟨i, p⟩) (s ⟨i, q⟩) * lt (s ⟨j, r⟩) (s ⟨j, v⟩) - lt (s ⟨j, r⟩) (s ⟨j, v⟩) * lt (s ⟨i, p⟩) (s ⟨i, q⟩)) (fun z => by
        have g := (L_lF n lev V E hmono hE z z.2.1).2 (s ⟨i, p⟩) (s ⟨i, q⟩) (s ⟨j, r⟩) (s ⟨j, v⟩) ((hsame _ _ _ _).2 rfl) ((hsame _ _ _ _).2 rfl)
        have n1 : s ⟨i, q⟩ ≠ s ⟨j, r⟩ := fun e => hij ((hsame _ _ q r).1 (by rw [e]))
        have n2 : s ⟨j, v⟩ ≠ s ⟨i, p⟩ := fun e => hij ((hsame _ _ p v).1 (by rw [e]))
        rw [if_neg n1, if_neg n2, sub_zero] at g
        simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, hev _ _ ((hsame _ _ _ _).2 rfl)]
        exact g)
    simp only [map_sub, map_mul] at e
    exact sub_eq_zero.1 e
  have hcap : ∀ Y : ℂ, (List.ofFn fun i => qdet (Xq i) (Y + shift (sz lev M) i)).prod = Formalism.QuantumDeterminants.capP χ Y • (1 : Module.End ℂ (Z ⧸ B.comap Z.subtype)) := fun Y => by
    have e1 : (List.ofFn fun i => qdet (Xq i) (Y + shift (sz lev M) i)).prod = ρ (fb (sz lev M) h Y) := by
      unfold fb
      rw [map_list_prod, List.map_ofFn]
      congr 2
      funext i
      simp only [Function.comp, map_qdet, Xq, s]
    rw [e1]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    obtain ⟨hz, e⟩ := hρ (fb (sz lev M) h Y) z
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [e, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    obtain ⟨w, w1, w2, w3⟩ := hG n lev (fa n Y) (fb (sz lev M) h Y) hmono
      (fun V _ _ E hE => GlobalTheory.T.center_action_commutes_levi_difference n M lev (sz lev M) h Y hmono hlev V E hE) V E hE dg z z.2.1 z.2.2.1 z.2.2.2
    have hq : ev E (fa n Y) = Formalism.QuantumDeterminants.capP χ Y • (1 : Module.End ℂ V) := by
      unfold fa
      rw [map_qdet]
      have := hSC Y
      simp only [ev, lt, FreeAlgebra.lift_ι_apply]
      exact this
    rw [hq] at w3
    refine ⟨-w, ?_, ?_, ?_⟩
    · intro A hA i hi; exact w1 A (fun e => hA (by simp [e])) i hi
    · intro A hA; exact w2 A (fun e => hA (by simp [e]))
    · rw [map_neg, ← w3]
      ext A
      simp
  set t : Cn n V := Pi.single (omU ε lev) u with ht
  obtain ⟨tc, tw⟩ := GlobalTheory.T.highest_weight_class_boundary_and_weight n ε lev V E γ u hmono hu
  have tsup : SuppIn (inU lev) t := by
    intro A hA i hi
    have : A = omU ε lev := by
      by_contra hne
      exact hA (by simp [ht, Pi.single_apply, hne])
    subst this
    exact (mem_filter.1 hi).2.2
  have tdeg : Deg dg t := by
    intro A hA
    have : A = omU ε lev := by
      by_contra hne
      exact hA (by simp [ht, Pi.single_apply, hne])
    rw [this]
  let tZ : Z := ⟨t, tsup, tdeg, tc⟩
  let tb : Z ⧸ B.comap Z.subtype := Submodule.Quotient.mk tZ
  have htb : tb ≠ 0 := by
    intro e
    rw [Submodule.Quotient.mk_eq_zero] at e
    obtain ⟨y, y1, y2, y3⟩ := e
    exact hu0 (hI n ε γ lev V E hgap hE hKU hLF hMin u y hu y1 y2 y3)
  let τ : Fin M → ℂ := fun i => ∑ a ∈ univ.filter (fun a => lev a = (i : ℕ)), (((γ a + wt (omU ε lev) a : ℝ)) : ℂ)
  have htr : ∀ i, (∑ p, Xq i p p) tb = τ i • tb := fun i => by
    simp only [LinearMap.sum_apply, τ, ← hsum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨hz, e⟩ := hρ (lt (s ⟨i, p⟩) (s ⟨i, p⟩)) tZ
    simp only [Xq, tb]
    rw [e, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (by simpa [tZ, hev _ _ rfl] using tw (s ⟨i, p⟩))
  obtain ⟨P, hP, hPe⟩ := L_core _ tb M (sz lev M) Xq (shift (sz lev M)) n χ τ htb hGl hCm hcap htr
  obtain ⟨σ, hσ⟩ := GlobalTheory.T.capelli_polynomial_permutation_match n M lev χ P (shift (sz lev M)) hM (fun i => ⟨(hP i).1, (hP i).2.1⟩) hPe
  refine ⟨σ, fun c => ?_⟩
  by_cases hc : c < M
  · have e := hσ ⟨c, hc⟩
    have hb := GlobalTheory.T.level_weight_sum_bound n M ε lev ⟨c, hc⟩ h
    simp only at e hb
    rw [e, (hP _).2.2]
    refine le_of_eq_of_le ?_ hb
    congr 1
    simp only [τ, shift, xv, sz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    push_cast
    ring
  · have : ∀ a, lev a ≠ c := fun a e => hc (e ▸ hM a)
    simp only [this, Finset.filter_false, Finset.sum_empty, sub_zero, norm_zero]
    positivity
end GlobalTheory.CompanionTheory.RgCOBlock

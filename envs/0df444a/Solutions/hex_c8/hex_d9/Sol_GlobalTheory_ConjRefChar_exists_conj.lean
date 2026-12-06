-- Prove2me | solution 1 for GlobalTheory.ConjRefChar.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:37.977074+00:00
-- url     : https://prove2.me/submissions/eba3fab0-2def-4065-a223-e5c49334f9aa

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoInfMulProd
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Definitions.hex_62.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateReferenceCharactersGoodEmbeddings
import Theorems.hex_65.hex_ce.Thm_GlobalTheory_ConjRefChar_exists_transport_of_norm
import Theorems.hex_8e.hex_e5.Thm_GlobalTheory_ConjRefChar_exists_pow_mem
import Theorems.hex_b9.hex_ca.Thm_GlobalTheory_ConjRefChar_hasInfExp_of_type
import Theorems.hex_df.hex_49.Thm_GlobalTheory_ConjRefChar_tauE_injective
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_a5.Thm_GlobalTheory_CharFin_char_finUnit_finite_order
import Theorems.hex_67.hex_3d.Thm_GlobalTheory_HeckeConj_angle_coe
import Theorems.hex_3b.hex_e9.Thm_GlobalTheory_HeckeConj_angle_idF
import Theorems.hex_ed.hex_ba.Thm_GlobalTheory_HeckeConj_angle_inc
import Theorems.hex_ec.hex_e3.Thm_GlobalTheory_HeckeConj_coe_prod_zpow
import Theorems.hex_be.hex_1d.Thm_GlobalTheory_HeckeConj_continuous_angle
import Theorems.hex_6b.hex_fb.Thm_GlobalTheory_HeckeConj_exists_type
import Theorems.hex_c5.hex_45.Thm_GlobalTheory_IdeleParts_congr_open_and_parts
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_c3.hex_00.Thm_GlobalTheory_Mem_HeckeExp_hasInfExp_unique
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_84.hex_45.Thm_GlobalTheory_Member_infiniteAdele_bijective
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_c3.hex_2d.Thm_GlobalTheory_SmoothForms_RealPts_tauE_injective
import Theorems.hex_34.hex_23.Thm_GlobalTheory_StdRat_tauE_injective
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct nonZeroDivisors Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjRefChar
open GlobalTheory.HeckeConj
set_option maxHeartbeats 2000000
namespace GlobalTheory.ConjRefChar
theorem _root_.solution (D : D7) (Q : Par D) (χ₀ : (AE D)ˣ →* Circle) (hH : IsHeckeChar D χ₀) (hF : ∀ a, χ₀ (idF D a) = 1)
    (hy : ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → ∃ y : Q.c.F, ((χ₀ x : Circle) : ℂ) = Q.c.F.val.toRingHom y)
    (c : D.what₂.Tau → ℚ) (hc : ∀ τ, HasInfExp D χ₀ τ (c τ)) (σ : Q.c.F →+* ℂ) :
    ∃ χ : (AE D)ˣ →* Circle, IsHeckeChar D χ ∧ (∀ a, χ (idF D a) = 1) ∧
      (∀ ℓ : D.what₂.Tau → D.what₂.Tau, (∀ ρ, relab Q.c σ (tauE D (ℓ ρ)) = tauE D ρ) → ∀ ρ, HasInfExp D χ ρ (c (ℓ ρ))) ∧
      ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → ∃ y : Q.c.F, ((χ₀ x : Circle) : ℂ) = Q.c.F.val.toRingHom y ∧
        ((χ x : Circle) : ℂ) = σ y := by
  obtain ⟨⟨θ, hθ⟩, hθ'⟩ := GlobalTheory.Member.infiniteAdele_bijective D
  obtain ⟨θc, θs, -⟩ := hθ' θ hθ
  have hfam : IsInfFam (fun τ => θ (tauE D τ)) := fun τ => hθ _
  obtain ⟨k, hk⟩ := exists_type D (fun τ => θ (tauE D τ)) hfam χ₀ hH.1 hF
  have hck : ∀ τ, c τ = k τ := fun τ => GlobalTheory.Mem.HeckeExp.hasInfExp_unique (hc τ) (hasInfExp_of_type D hfam hk τ)
  obtain ⟨hop, a, b, -, bc, hab, ha, hb⟩ := GlobalTheory.IdeleParts.congr_open_and_parts D
  obtain ⟨N, hN, hN1, m, hm, hm1⟩ := GlobalTheory.CharFin.char_finUnit_finite_order D χ₀ hH.1
  have hbu : ∀ x ∈ intIdeles D, FinUnit (b x) := fun x hx =>
    ⟨(hb x).1, (hb x).2 ▸ hx.1, by rw [← map_inv, (hb _).2]; exact hx.2⟩
  let A : (AE D)ˣ →* Circle := ∏ τ, angle D (θ (relab Q.c σ (tauE D τ))) ^ k τ
  have hA : ∀ x, A x = ∏ τ, angle D (θ (relab Q.c σ (tauE D τ))) x ^ k τ := fun x => by
    simp only [A, MonoidHom.finset_prod_apply, MonoidHom.zpow_apply]
  have Ac : Continuous A := by
    rw [show (A : _ → _) = _ from funext hA]
    exact continuous_finset_prod _ fun τ _ => (continuous_angle D (θc _)).zpow _
  have key : ∀ (e : D.host.Eˣ) (r : (AF D.host.F)ˣ) (x : (AE D)ˣ), Units.map (incA D).toMonoidHom e * idF D r = x →
      ∃ w : Q.c.F, ((χ₀ (b x) : Circle) : ℂ) = Q.c.F.val.toRingHom w⁻¹ ∧ ((A x : Circle) : ℂ) = σ w := by
    intro e r x hx
    have han : ∀ τ, ((angle D (θ τ) x : Circle) : ℂ) =
        τ ((e : D.host.E) / IsCMField.complexConj D.host.E (e : D.host.E)) := fun τ => by
      rw [← hx, map_mul, angle_idF D (θs τ), mul_one, angle_inc D (hθ τ)]
    generalize (e : D.host.E) / IsCMField.complexConj D.host.E (e : D.host.E) = w at han
    have h0 : χ₀ (a x) * χ₀ (b x) = 1 := by
      rw [← map_mul, ← hab, ← hx, map_mul, hH.2, hF, mul_one]
    have h1 : ((χ₀ (a x) : Circle) : ℂ) = Q.c.F.val.toRingHom (∏ τ, embF Q.c (tauE D τ) w ^ k τ) := by
      rw [hk _ (ha _).2, coe_prod_zpow, map_prod]
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [map_zpow₀, angle_coe, (ha _).1, ← angle_coe, han]
      rfl
    refine ⟨∏ τ, embF Q.c (tauE D τ) w ^ k τ, ?_, ?_⟩
    · rw [map_inv₀, ← h1, ← Circle.coe_inv, ← eq_inv_of_mul_eq_one_right h0]
    · rw [hA, coe_prod_zpow, map_prod]
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [map_zpow₀, han]
      rfl
  obtain ⟨ψ, ψc, hψ⟩ := exists_transport_of_norm Q.c.F.val.toRingHom σ (χ₀.comp b) (fun x => hy _ (hb x).1)
    (fun x y hxy => by
      obtain ⟨n, hn, e, he⟩ := exists_pow_mem D x
      obtain ⟨w, hw1, hw2⟩ := key e 1 _ (by rw [map_one, mul_one])
      have h1 := hm1 _ (hbu _ he)
      rw [map_mul, map_mul, map_inv, map_inv, mul_pow, inv_pow, mul_inv_eq_one, map_pow, map_pow] at h1
      have h2 : (y ^ n) ^ m = w⁻¹ ^ m := Q.c.F.val.toRingHom.injective (by
        rw [map_pow, map_pow, map_pow, ← hxy, ← hw1, ← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_pow, ← h1]
        rfl)
      have h3 : ‖σ y‖ ^ (n * m) = 1 := by
        rw [← norm_pow, ← map_pow, pow_mul, h2, map_pow, map_inv₀, ← hw2, norm_pow, norm_inv, Circle.norm_coe, inv_one,
          one_pow]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_pos hn hm).ne').1 h3) _
    ((hop N hN).mem_nhds
      ⟨(intIdeles D).one_mem.1, (intIdeles D).one_mem.2, 0, zero_mem _, by
        show finPart D 1 - 1 = _
        rw [RingHom.map_one, sub_self, nsmul_zero]⟩)
    (fun x hx => hN1 _ (hbu x ⟨hx.1, hx.2.1⟩) (by rw [(hb _).2]; exact hx.2.2))
  have triv : ∀ (e : D.host.Eˣ) (r : (AF D.host.F)ˣ) (x : (AE D)ˣ), Units.map (incA D).toMonoidHom e * idF D r = x →
      (A * ψ) x = 1 := fun e r x hx => by
    obtain ⟨w, hw1, hw2⟩ := key e r x hx
    refine Circle.ext ?_
    show ((A x : Circle) : ℂ) * ((ψ x : Circle) : ℂ) = 1
    rw [hψ x _ hw1, map_inv₀, ← hw2, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  refine ⟨A * ψ, ⟨Ac.mul ψc, fun e => triv e 1 _ (by rw [map_one, mul_one])⟩,
    fun r => triv 1 r _ (by rw [map_one, one_mul]), fun ℓ hℓ ρ => ?_, fun x hx => ?_⟩
  · rw [hck]
    refine hasInfExp_of_type D hfam (k := fun ρ => k (ℓ ρ)) (fun x hx => ?_) ρ
    have hl : Function.Bijective ℓ := Finite.injective_iff_bijective.1 fun ρ ρ' h =>
      tauE_injective D (by rw [← hℓ ρ, h, hℓ])
    have h1 : ψ x = 1 := by
      obtain ⟨y, hy1⟩ := hy _ (hb x).1
      have h2 : χ₀ (b x) = 1 := by
        rw [hk _ ((hb x).2.trans hx)]
        refine Finset.prod_eq_one fun τ _ => ?_
        rw [show angle D (θ (tauE D τ)) (b x) = 1 from Circle.ext (by rw [angle_coe, (hb x).1]; simp), one_zpow]
      exact Circle.ext ((hψ x 1 (by rw [MonoidHom.comp_apply, h2, map_one, Circle.coe_one])).trans (map_one σ))
    rw [MonoidHom.mul_apply, h1, mul_one, hA]
    exact (Fintype.prod_bijective ℓ hl _ _ fun ρ => by rw [hℓ]).symm
  · obtain ⟨y, hy⟩ := hy x hx
    have han : ∀ u : (AE D)ˣ, infPart D (u : AE D) = 1 → ∀ τ, angle D (θ τ) u = 1 := fun u hu τ =>
      Circle.ext (by rw [angle_coe, hu]; simp)
    have h1 : χ₀ (b x) = χ₀ x := by
      conv_rhs => rw [hab x, map_mul, hk _ (ha _).2]
      simp only [han _ ((ha x).1.trans hx), one_zpow, Finset.prod_const_one, one_mul]
    refine ⟨y, hy, ?_⟩
    have h3 : A x = 1 := by simp only [hA, han _ hx, one_zpow, Finset.prod_const_one]
    rw [MonoidHom.mul_apply, h3, one_mul]
    exact hψ x y ((congrArg _ h1).trans hy)
end GlobalTheory.ConjRefChar

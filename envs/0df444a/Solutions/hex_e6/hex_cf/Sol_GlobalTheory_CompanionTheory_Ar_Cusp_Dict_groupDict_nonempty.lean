-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.groupDict_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:32:03.413148+00:00
-- url     : https://prove2.me/submissions/826b7f7f-a0c1-45a9-9a21-5bc2ef7b8f8f

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_b1.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLatticeEmbeddingStatement
import Definitions.hex_1a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LatticeStabilizerEquivAutomorphismsStatement
import Definitions.hex_75.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameInversePropertiesStatement
import Definitions.hex_66.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArchimedeanUnitaryRepresentationStatement
import Definitions.hex_e8.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArchimedeanUnitarySurjectiveStatement
import Definitions.hex_5d.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArchimedeanActionOnLatticeVectorsStatement
import Definitions.hex_94.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMajorantOfPositiveFrameStatement
import Definitions.hex_93.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAdaptedFrameBisStatement
import Definitions.hex_6a.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameDeterminesLatticeStatement
import Definitions.hex_9c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameOfEquivalentStatement
import Definitions.hex_c1.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameChangeUnitaryStatement
import Definitions.hex_41.hex_76.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormSqEqAdaptedFrameSumStatement
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTranslatedRiemannLatticeStatement
import Definitions.hex_65.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicAdaptedFrameOnBallStatement
import Definitions.hex_46.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChangeStatement
import Definitions.hex_cc.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusMulStatement
import Definitions.hex_fd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusZeroEqIffUnitaryStatement
import Definitions.hex_28.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusTransitiveStatement
import Definitions.hex_58.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusZeroContinuousStatement
import Definitions.hex_47.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExistsStatement
import Definitions.hex_72.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGroupDictionary
import Theorems.hex_f3.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_eqvBy_symm
import Theorems.hex_4d.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_zero_mem_ballDom
import Theorems.hex_c0.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_star_mulVec_dot
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_61.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallConvex_zero_mem_ballDom
import Theorems.hex_ca.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_LatEmbEx_zero_mem_ballDom
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_c9.hex_46.Thm_GlobalTheory_T_adapted_frame_change_unitary
import Theorems.hex_ac.hex_06.Thm_GlobalTheory_T_adapted_frame_determines_lattice
import Theorems.hex_f6.hex_29.Thm_GlobalTheory_T_adapted_frame_inverse_properties
import Theorems.hex_9e.hex_4c.Thm_GlobalTheory_T_adapted_frame_of_equivalent
import Theorems.hex_d9.hex_a4.Thm_GlobalTheory_T_archimedean_action_on_lattice_vectors
import Theorems.hex_47.hex_5c.Thm_GlobalTheory_T_archimedean_unitary_representation
import Theorems.hex_a3.hex_b4.Thm_GlobalTheory_T_archimedean_unitary_surjective
import Theorems.hex_d0.hex_75.Thm_GlobalTheory_T_ball_automorphism_inverse_exists
import Theorems.hex_8b.hex_42.Thm_GlobalTheory_T_ball_mobius_holomorphic_potential_change
import Theorems.hex_63.hex_70.Thm_GlobalTheory_T_ball_mobius_mul
import Theorems.hex_ad.hex_14.Thm_GlobalTheory_T_ball_mobius_transitive
import Theorems.hex_5d.hex_62.Thm_GlobalTheory_T_ball_mobius_zero_continuous
import Theorems.hex_08.hex_2e.Thm_GlobalTheory_T_ball_mobius_zero_eq_iff_unitary
import Theorems.hex_a5.hex_fe.Thm_GlobalTheory_T_exists_adapted_frame_bis
import Theorems.hex_c9.hex_af.Thm_GlobalTheory_T_exists_lattice_embedding
import Theorems.hex_1b.hex_60.Thm_GlobalTheory_T_exists_majorant_of_positive_frame
import Theorems.hex_12.hex_f9.Thm_GlobalTheory_T_exists_translated_riemann_lattice
import Theorems.hex_df.hex_b9.Thm_GlobalTheory_T_holomorphic_adapted_frame_on_ball
import Theorems.hex_38.hex_06.Thm_GlobalTheory_T_lattice_stabilizer_equiv_automorphisms
import Theorems.hex_4e.hex_a2.Thm_GlobalTheory_T_normSq_eq_adapted_frame_sum
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_79.hex_6f.Thm_GroundTheory_Automorphic_conjCME_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_hermTraceBilin_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.conjCME_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.hermTraceBilin_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ)
    (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (H : Host E) (F : UnivFam E Ψ j j' n g Λ), Nonempty (GroupDict F) := by
  intro E _ _ _ Ψ _ j j' n g Λ _ _ H F
  classical
  obtain ⟨C⟩ := GlobalTheory.T.exists_lattice_embedding E Ψ j j' n g Λ H F
  have h0 : (0 : Fin n → ℂ) ∈ ballDom F.q := zero_mem_ballDom F.q
  have hform : ∀ t, (F.R t).form = F.form := F.form_eq
  obtain ⟨A0, hA0⟩ := GlobalTheory.T.exists_adapted_frame_bis E Ψ j j' n g Λ F C (F.R 0) (hform 0) (F.sig 0 h0)
  have fct := fun τ => GlobalTheory.T.adapted_frame_inverse_properties E Ψ j j' n g Λ F C τ (A0 τ) (hA0.unit τ)
  obtain ⟨hmul, hone, huni, hcont⟩ := GlobalTheory.T.archimedean_unitary_representation E Ψ j j' n g Λ F C
  have hinv : ∀ (a : C.Arch) τ, C.tm a τ * C.tm a⁻¹ τ = 1 := by
    intro a τ
    rw [← hmul, mul_inv_cancel, hone]
  have hinv' : ∀ (a : C.Arch) τ, C.tm a⁻¹ τ * C.tm a τ = 1 := by
    intro a τ
    rw [← hmul, inv_mul_cancel, hone]
  let Pt : Ψ → Matrix (Fin (j + j')) (Fin (j + j')) ℂ := fun τ => (C.cinv (A0 τ) τ)ᴴ * C.cinv (A0 τ) τ
  obtain ⟨M, hMlen, hMstab⟩ := GlobalTheory.T.exists_majorant_of_positive_frame E Ψ j j' n g Λ F C Pt (fun τ => (fct τ).2.2.1) (fun τ => (fct τ).2.2.2.1)

  have hrot : ∀ a : C.Arch, ∃ R' : RiemLat E g Λ, R'.form = (F.R 0).form ∧ R'.B = (F.R 0).B ∧
      (∀ x, R'.P x = C.perExt (F.R 0) fun τ => C.tm a⁻¹ τ *ᵥ C.vec x τ) ∧
      C.IsAdapted R' (fun τ => C.tm a τ * A0 τ) := by
    intro a
    obtain ⟨R', h1, h2, h3, h4⟩ := GlobalTheory.T.exists_translated_riemann_lattice E Ψ j j' n g Λ F C (F.R 0) (C.tm a) (C.tm a⁻¹) (hform 0) (hinv a)
      (huni a)
    exact ⟨R', h1, h2, h3, h4 A0 hA0⟩
  choose rot rform rB rP rad using hrot
  have rform' : ∀ a, (rot a).form = F.form := fun a => (rform a).trans (hform 0)
  have rsig : ∀ a, (rot a).HasSig F.σ j j' := by
    intro a
    have := F.sig 0 h0
    unfold RiemLat.HasSig at this ⊢
    rw [rB a]
    exact this
  have hu : ∀ a, ∃! t, t ∈ ballDom F.q ∧ (F.R t).EqvBy (rot a) 1 := fun a => F.univ (rot a) (rform' a) (rsig a)
  have hex := fun a => (hu a).exists
  choose π hπ using hex
  have huniq : ∀ a t, t ∈ ballDom F.q → (F.R t).EqvBy (rot a) 1 → π a = t := fun a t ht he =>
    (hu a).unique (hπ a) ⟨ht, he⟩
  have radπ : ∀ a, C.IsAdapted (F.R (π a)) (fun τ => C.tm a τ * A0 τ) := fun a =>
    GlobalTheory.T.adapted_frame_of_equivalent E Ψ j j' n g Λ F C (rot a) (F.R (π a)) _ (rad a) (eqvBy_symm (hπ a).2)
  have aUnit : ∀ (a : C.Arch) τ, (C.tm a τ * A0 τ)ᴴ * C.sgr τ * (C.tm a τ * A0 τ) = sgI j j' := fun a τ =>
    ((fct τ).2.2.2.2.1 _ _ (hinv a τ) (huni a τ)).1
  have aCinv : ∀ (a : C.Arch) τ, C.cinv (C.tm a τ * A0 τ) τ = C.cinv (A0 τ) τ * C.tm a⁻¹ τ := fun a τ =>
    ((fct τ).2.2.2.2.1 _ _ (hinv a τ) (huni a τ)).2.1
  let u : C.Arch → Ψ → Matrix (Sg j j') (Sg j j') ℂ := fun a τ => C.cinv (A0 τ) τ * (C.tm a τ * A0 τ)
  have uU : ∀ a τ, IsSgU (u a τ) := fun a τ => ((fct τ).2.2.2.2.1 _ _ (hinv a τ) (huni a τ)).2.2.1
  have uMul : ∀ a b τ, u (a * b) τ = u a τ * u b τ := by
    intro a b τ
    have h1 : A0 τ * C.cinv (A0 τ) τ = 1 := (fct τ).2.1
    show C.cinv (A0 τ) τ * (C.tm (a * b) τ * A0 τ) = C.cinv (A0 τ) τ * (C.tm a τ * A0 τ) * (C.cinv (A0 τ) τ * (C.tm b τ * A0 τ))
    rw [hmul]
    have e : C.cinv (A0 τ) τ * (C.tm a τ * A0 τ) * (C.cinv (A0 τ) τ * (C.tm b τ * A0 τ)) =
        C.cinv (A0 τ) τ * C.tm a τ * ((A0 τ * C.cinv (A0 τ) τ) * (C.tm b τ * A0 τ)) := by
      simp only [Matrix.mul_assoc]
    rw [e, h1, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨Z, G₁, hZ, hG₁, hZeq, hpot⟩ := GlobalTheory.T.holomorphic_adapted_frame_on_ball E Ψ j j' n g Λ F C A0 hA0
  have hZπ : ∀ a, Z (π a) = moebBall F.q (u a) 0 := fun a => hZeq _ (hπ a).1 _ (radπ a)

  have hsurj : ∀ t ∈ ballDom F.q, ∃ a, π a = t := by
    intro t ht
    obtain ⟨At, hAt⟩ := GlobalTheory.T.exists_adapted_frame_bis E Ψ j j' n g Λ F C (F.R t) (hform t) (F.sig t ht)
    obtain ⟨a, ha⟩ := GlobalTheory.T.archimedean_unitary_surjective E Ψ j j' n g Λ F C (fun τ => At τ * C.cinv (A0 τ) τ)
      (fun τ => (fct τ).2.2.2.2.2 _ (hAt.unit τ))
    have hAa : (fun τ => C.tm a τ * A0 τ) = At := by
      funext τ
      rw [ha τ, Matrix.mul_assoc, (fct τ).1, Matrix.mul_one]
    have h1 := rad a
    rw [hAa] at h1
    exact ⟨a, huniq a t ht (GlobalTheory.T.adapted_frame_determines_lattice E Ψ j j' n g Λ F C (F.R t) (rot a) At (hform t) (rform' a) hAt h1)⟩

  let v : C.Arch → C.Arch → Ψ → Matrix (Sg j j') (Sg j j') ℂ := fun a b τ =>
    C.cinv (C.tm a τ * A0 τ) τ * (C.tm b τ * A0 τ)
  have vEq : ∀ a b τ, v a b τ = u (a⁻¹ * b) τ := by
    intro a b τ
    show C.cinv (C.tm a τ * A0 τ) τ * (C.tm b τ * A0 τ) = C.cinv (A0 τ) τ * (C.tm (a⁻¹ * b) τ * A0 τ)
    rw [aCinv, hmul]
    simp only [Matrix.mul_assoc]
  have hfib1 : ∀ a b, π a = π b ↔ ∀ τ, (v a b τ)ᴴ * v a b τ = 1 := by
    intro a b
    have key := GlobalTheory.T.adapted_frame_change_unitary E Ψ j j' n g Λ F C (F.R (π a)) _ (fun τ => C.tm b τ * A0 τ) (hform _) (radπ a) (aUnit b)
    rw [← show (C.IsAdapted (F.R (π a)) (fun τ => C.tm b τ * A0 τ)) ↔ π a = π b from ?_]
    · exact key
    constructor
    · intro h
      exact (huniq b (π a) (hπ a).1 (GlobalTheory.T.adapted_frame_determines_lattice E Ψ j j' n g Λ F C (F.R (π a)) (rot b) _ (hform _) (rform' b) h (rad b))).symm
    · intro h
      rw [h]
      exact radπ b
  have hfib2 : ∀ a b, π a = π b ↔ a⁻¹ * b ∈ M.stab := by
    intro a b
    rw [hfib1, hMstab]
    refine forall_congr' fun τ => ?_
    rw [vEq]
    exact ((fct τ).2.2.2.2.1 _ _ (hinv _ τ) (huni _ τ)).2.2.2
  have hfib3 : ∀ a b, Z (π a) = Z (π b) → π a = π b := by
    intro a b h
    rw [hZπ, hZπ] at h
    rw [hfib1]
    have hb : (fun τ => u a τ * u (a⁻¹ * b) τ) = u b := by
      funext τ
      rw [← uMul, mul_inv_cancel_left]
    have := (GlobalTheory.T.ball_mobius_zero_eq_iff_unitary Ψ j j' n F.q (u a) (u (a⁻¹ * b)) (uU a) (uU _)).1 (by rw [hb]; exact h)
    intro τ
    rw [vEq]
    exact this τ
  have hbij : Set.BijOn Z (ballDom F.q) (ballDom F.q) := by
    have hmaps : Set.MapsTo Z (ballDom F.q) (ballDom F.q) := by
      intro t ht
      obtain ⟨a, rfl⟩ := hsurj t ht
      rw [hZπ]
      exact (GlobalTheory.T.ball_mobius_holomorphic_potential_change Ψ j j' n F.q (u a) (uU a)).2.1 h0
    refine ⟨hmaps, ?_, ?_⟩
    · intro t ht t' ht' h
      obtain ⟨a, rfl⟩ := hsurj t ht
      obtain ⟨b, rfl⟩ := hsurj t' ht'
      exact hfib3 a b h
    · intro s hs
      obtain ⟨w, hw, hws⟩ := GlobalTheory.T.ball_mobius_transitive Ψ j j' n F.q s hs
      obtain ⟨a, ha⟩ := GlobalTheory.T.archimedean_unitary_surjective E Ψ j j' n g Λ F C (fun τ => (A0 τ * w τ) * C.cinv (A0 τ) τ) (fun τ => by
        refine (fct τ).2.2.2.2.2 _ ?_
        have hw' := hw τ
        unfold IsSgU at hw'
        rw [← hw', ← (hA0.unit τ)]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc])
      have hua : u a = w := by
        funext τ
        show C.cinv (A0 τ) τ * (C.tm a τ * A0 τ) = w τ
        rw [ha τ, Matrix.mul_assoc (A0 τ * w τ), (fct τ).1, Matrix.mul_one, ← Matrix.mul_assoc, (fct τ).1, Matrix.one_mul]
      refine ⟨π a, (hπ a).1, ?_⟩
      rw [hZπ, hua, hws]
  obtain ⟨Y, hY, hYZ⟩ := GlobalTheory.T.ball_automorphism_inverse_exists Ψ j j' n F.q Z G₁ hZ hbij hG₁ hpot
  have hπY : ∀ a, π a = Y (moebBall F.q (u a) 0) := fun a => by
    rw [← hZπ, (hYZ _ (hπ a).1).2.2]
  have hucont : Continuous fun a : C.Arch => moebBall F.q (u a) 0 := by
    refine GlobalTheory.T.ball_mobius_zero_continuous Ψ j j' n F.q C.Arch u (fun τ => ?_) uU
    exact continuous_const.matrix_mul ((hcont τ).matrix_mul continuous_const)
  have hmem : ∀ a, moebBall F.q (u a) 0 ∈ ballDom F.q := fun a =>
    (GlobalTheory.T.ball_mobius_holomorphic_potential_change Ψ j j' n F.q (u a) (uU a)).2.1 h0
  obtain ⟨α, hα⟩ := GlobalTheory.T.lattice_stabilizer_equiv_automorphisms E Ψ j j' n g Λ F C
  refine ⟨{ h := C.h, e := C.e, e_inj := C.e_inj, e_smul := C.e_smul, Dn := C.Dn, integral := C.integral, orth := C.orth,
            M := M, κ := 2 * C.c, κ_pos := by have := C.c_pos; positivity, π := π, π_cont := ?_, π_range := ?_,
            π_fibre := hfib2, len := ?_, α := α, α_eq := hα, α_act := ?_, act := ?_ }⟩
  · have : π = fun a => Y (moebBall F.q (u a) 0) := funext hπY
    rw [this]
    exact hY.continuousOn.comp_continuous hucont hmem
  · ext t
    constructor
    · rintro ⟨a, rfl⟩
      exact (hπ a).1
    · intro ht
      exact hsurj t ht
  · intro a x
    rw [GlobalTheory.T.normSq_eq_adapted_frame_sum E Ψ j j' n g Λ F C _ _ (hform _) (radπ a) x, hMlen a x]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [aCinv, ← Matrix.mulVec_mulVec, star_mulVec_dot]
  · intro γ a
    obtain ⟨k₁, hk₁⟩ := (hπ a).2
    obtain ⟨k₂, hk₂⟩ := (hπ (archEmbed C.h (Pi.basisFun E (Fin (j + j'))) γ * a)).2
    refine ⟨k₁.trans k₂.symm, fun x => ?_⟩
    have e1 : (rot (archEmbed C.h (Pi.basisFun E (Fin (j + j'))) γ * a)).P ((α γ).1 x) = (rot a).P x := by
      rw [rP, rP]
      congr 1
      funext τ
      have hv : C.vec ((α γ).1 x) τ = C.tm (archEmbed C.h (Pi.basisFun E (Fin (j + j'))) γ) τ *ᵥ C.vec x τ := by
        rw [GlobalTheory.T.archimedean_action_on_lattice_vectors E Ψ j j' n g Λ F C]
        funext i
        show embOf (F.σ τ) (C.e ((α γ).1 x) i) = _
        rw [hα]
      rw [hv, Matrix.mulVec_mulVec, ← hmul, _root_.mul_inv_rev, inv_mul_cancel_right]
    have e2 := hk₂ ((α γ).1 x)
    have e3 := hk₁ x
    simp only [LinearEquiv.coe_one, id_eq] at e2 e3
    rw [e1, e3] at e2
    simp only [LinearEquiv.trans_apply]
    rw [e2, LinearEquiv.symm_apply_apply]
  · intro a₀
    obtain ⟨hm1, hm2, G₂, hG₂, hpot₂⟩ := GlobalTheory.T.ball_mobius_holomorphic_potential_change Ψ j j' n F.q (u a₀) (uU a₀)
    have hZm : Set.MapsTo Z (ballDom F.q) (ballDom F.q) := hbij.mapsTo
    have hYm : Set.MapsTo Y (ballDom F.q) (ballDom F.q) := fun t ht => (hYZ t ht).1
    have hAm : Set.MapsTo (fun t => Y (moebBall F.q (u a₀) (Z t))) (ballDom F.q) (ballDom F.q) := fun t ht =>
      hYm (hm2 (hZm ht))
    have hAd : DifferentiableOn ℂ (fun t => Y (moebBall F.q (u a₀) (Z t))) (ballDom F.q) :=
      hY.comp (hm1.comp hZ hZm) (hm2.comp hZm)
    refine ⟨fun t => Y (moebBall F.q (u a₀) (Z t)),
      fun t => G₁ t + G₂ (Z t) - G₁ (Y (moebBall F.q (u a₀) (Z t))), hAd,
      (hG₁.add (hG₂.comp hZ hZm)).sub (hG₁.comp hAd hAm), ?_, ?_⟩
    · intro a
      show π (a₀ * a) = Y (moebBall F.q (u a₀) (Z (π a)))
      rw [hπY (a₀ * a), hZπ a, ← GlobalTheory.T.ball_mobius_mul Ψ j j' n F.q (u a₀) (u a) (uU a₀) (uU a) 0 h0]
      congr 2
      funext τ
      exact uMul a₀ a τ
    · intro t ht
      have hs := hZm ht
      have hA := hAm ht
      have e1 := hpot _ hA
      have e2 : Z (Y (moebBall F.q (u a₀) (Z t))) = moebBall F.q (u a₀) (Z t) := (hYZ _ (hm2 hs)).2.1
      rw [e2, hpot₂ _ hs, hpot t ht] at e1
      simp only [Complex.add_re, Complex.sub_re]
      linarith
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict

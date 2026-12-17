-- Prove2me | solution 1 for GlobalTheory.FlagSec.exists_isFrameSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:41:48.205971+00:00
-- url     : https://prove2.me/submissions/1827799a-bf77-4364-8bf9-237a3cc284ef

import Mathlib
import Definitions.hex_d0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagAgree
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_ee.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepOfIsEigBasis
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FlagSec_coord_rel
import Theorems.hex_3a.hex_ed.Thm_GlobalTheory_FlagSec_coeff_eq
import Theorems.hex_d3.hex_8a.Thm_GlobalTheory_FlagSec_value_eq
import Theorems.hex_ce.hex_e2.Thm_GlobalTheory_FlagSec_indep_of_isEigBasis
import Theorems.hex_a3.hex_4a.Thm_GlobalTheory_FlagSec_exists_unit
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_4b.hex_58.Thm_Formalism_HC_D7_exists_unit
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_87.hex_23.Thm_GlobalTheory_AmpModel_exists_unit
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_AssocDescent_exists_unit
import Theorems.hex_35.hex_28.Thm_GlobalTheory_CoordSep_IsThetaFam_exists_unit
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FactorDepth_isTanAtG_map
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_35.hex_64.Thm_GlobalTheory_FourthSide_exists_unit
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_FrameCmp_GeoCmp_exists_unit
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_FrameCmp_TraitCmp_exists_unit
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_d4.hex_47.Thm_GlobalTheory_GenLimit_exists_unit
import Theorems.hex_f9.hex_8c.Thm_GlobalTheory_GeneratorLaw_Rep_exists_unit
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_83.hex_49.Thm_GlobalTheory_GradedPieces_coeff_eq
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_4d.hex_21.Thm_GlobalTheory_KS_EndClass_comb_unique
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_a7.hex_aa.Thm_GlobalTheory_KeyOnPol_exists_unit
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_64.hex_24.Thm_GlobalTheory_LevelComparison_exists_unit
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_MapToProj_exists_unit
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_1a.hex_8c.Thm_GlobalTheory_Reg_ReframeEx_comb_unique
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_c8.hex_f3.Thm_GlobalTheory_Reg_VecComb_comb_unique
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_SS_LiftTorus_exists_unit
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_SecLift_exists_unit
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_e4.hex_b8.Thm_GlobalTheory_ShortSpanCompare_exists_unit
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_Specialise_HasCoords_exists_unit
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_15.hex_38.Thm_GlobalTheory_TanBasisLocal_comb_unique
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_95.hex_37.Thm_GlobalTheory_TransferCompare_BoundedDenominators_exists_unit
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_be.hex_10.Thm_GlobalTheory_UT_PrimPull_exists_unit
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_ZH_CrdIso_exists_unit
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_ab.hex_b6.Thm_GlobalTheory_ZH_PowSec_exists_unit
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagSec
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.TangentOrigin
open GlobalTheory.FlagCov
namespace GlobalTheory.FlagSec
theorem _root_.solution : ∀ (D : D7) (O : Setup D) (c : O.s.Comp) (Bs : Scheme.{0}) (E : D.what₂.Tau × Bool → Bs.Modules)
    (hE : ∀ a, IsVB (E a) (rkB D.what₂.Tau O.N O.j a)) (Bg : Scheme.{0}) (jB : Bg ⟶ Bs) (πB : Bg ⟶ gen O.s.T.Z)
    (u : ∀ a, FrAssign O.s.T.Z (E a) (rkB D.what₂.Tau O.N O.j a) jB)
    (hu : ∀ a, IsLieFrames O.s.T.Z O.κ.e jB πB (E a) _ (embB D a) (!a.2) (u a))
    (Y₀ : Scheme.{0}) (π₀ : Y₀ ⟶ Bs)
    (fl₀ : ∀ a, Vert.Flag ((Scheme.Modules.pullback π₀).obj (E a)) (rkB D.what₂.Tau O.N O.j a))
    (G : Scheme.{0}) [IsIntegral G] (j : G ⟶ Y₀) (πG : G ⟶ (O.var c).X) (φ : (O.var c).Fn →+* G.functionField)
    (_ : G.fromSpecStalk (genericPoint G) ≫ πG = spMap φ ≫ (O.var c).X.fromSpecStalk (genericPoint (O.var c).X))
    (jG : G ⟶ Bg) (_ : jG ≫ jB = j ≫ π₀) (_ : jG ≫ πB = πG ≫ (O.Φ.C c).π),
    (∀ a (hr : rkB D.what₂.Tau O.N O.j a = O.S.Dw.mult (embB D a)), GlobalTheory.FlagCov.FlagAgree hE jB πB u π₀ fl₀ j φ jG a hr) →
    ∃ r : ∀ a i, (((fl₀ a).root i).pull j).ι → G.functionFieldˣ,
      ∀ a i (hr : rkB D.what₂.Tau O.N O.j a = O.S.Dw.mult (embB D a)),
        GlobalTheory.FlagCov.IsFrameSec hE jB πB u π₀ fl₀ j φ jG a i hr (r a i) := by
  intro D O c Bs E hE Bg jB πB u hu Y₀ π₀ fl₀ G _ j πG φ hgen jG h1 h2 hA
  suffices h : ∀ a i, ∃ r : (((fl₀ a).root i).pull j).ι → G.functionFieldˣ,
      ∀ hr : rkB D.what₂.Tau O.N O.j a = O.S.Dw.mult (embB D a), IsFrameSec hE jB πB u π₀ fl₀ j φ jG a i hr r by
    choose r hr using h
    exact ⟨r, hr⟩
  intro a i
  by_cases hr : rkB D.what₂.Tau O.N O.j a = O.S.Dw.mult (embB D a)
  swap
  · exact ⟨fun _ => 1, fun h => (hr h).elim⟩
  have := (hE a).isQuasicoherent
  obtain ⟨hA1, hA2⟩ := hA a hr
  obtain ⟨hu1, hu2, -⟩ := hu a
  have hx0 : genPt G ≫ jG ≫ πB ≫ genι O.s.T.Z =
      spMap φ ≫ genericPt (O.Φ.C c).Y ≫ (O.Φ.C c).π ≫ genι O.s.T.Z := by
    rw [reassoc_of% h2]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hgen).trans (Category.assoc _ _ _))
  have hz : (genPt G ≫ jG) ≫ jB = (genPt G ≫ j) ≫ π₀ := by rw [Category.assoc, h1, Category.assoc]
  have hv : ∀ k, IsTanAtG O.s.T.Z.t (genPt G ≫ jG ≫ πB ≫ genι O.s.T.Z)
      (spMap (dualMap φ) ≫ (O.Φ.C c).f0.v (embB D a) k) := fun k =>
    hx0 ▸ GlobalTheory.FactorDepth.isTanAtG_map _ φ ((O.Φ.C c).f0.tan _ k)
  have hvi : Indep O.s.T.Z.t (genPt G ≫ jG ≫ πB ≫ genι O.s.T.Z)
      fun k => spMap (dualMap φ) ≫ (O.Φ.C c).f0.v (embB D a) k :=
    hx0 ▸ Indep.map φ ((O.Φ.C c).f0.tan _) (indep_of_isEigBasis
      ⟨fun k => ⟨(O.Φ.C c).f0.tan _ k, (O.Φ.C c).f0.eig _ k⟩, fun w hw => (O.Φ.C c).f0.basis _ w hw.1 hw.2⟩)
  have hb := fun V f hf hxV => hu1 V f hf G.functionField (genPt G ≫ jG) hxV
    (Spec.preimage ((genPt G ≫ jG) ≫ πB ≫ genStr O.s.T.Z ≫ spMap O.κ.e.toRingHom)).hom (Spec.map_preimage _).symm
  have hT := fun V V' f f' hf hf' hx hx' hxx => hu2 V V' f f' hf hf' G.functionField (genPt G ≫ jG) hx hx' hxx
  rw [Category.assoc _ jG (πB ≫ genι _)] at hb hT
  have hut := fun V f hf hxV k => ((hb V f hf hxV).1 k).1
  have hui := fun V f hf hxV => indep_of_isEigBasis (hb V f hf hxV)
  clear hb hu1 hu2
  obtain ⟨τ, _ | _⟩ := a
  · have key := fun ch : (((fl₀ (τ, false)).root i).pull j).ι => exists_unit
      (fun val : G.functionField => ∃ (V : Bs.Opens) (f : _ → Γ(E (τ, false), V)) (hf : IsFrame f) (W : Y₀.Opens)
        (hW : W ≤ (ch PUnit.unit).U) (hWV : W ≤ π₀ ⁻¹ᵁ V) (t : Γ((fl₀ (τ, false)).F i.succ, W))
        (_ : ((fl₀ (τ, false)).π i).app W t = Twist.resM _ hW ((ch PUnit.unit).e 0))
        (hx : ⊤ ≤ (genPt G ≫ j) ⁻¹ᵁ W) (hxV : ⊤ ≤ ((genPt G ≫ jG) ≫ jB) ⁻¹ᵁ V)
        (k : Fin (O.S.Dw.mult (embB D (τ, false)))) (d : _ → G.functionField),
        IsCombAtG O.s.T.Z.t (genPt G ≫ jG ≫ πB ≫ genι O.s.T.Z) (u _ V f hf G.functionField (genPt G ≫ jG) hxV) d
          (spMap (dualMap φ) ≫ (O.Φ.C c).f0.v (embB D (τ, false)) k) ∧
        (k : ℕ) + i + 1 = rkB D.what₂.Tau O.N O.j (τ, false) ∧
        ∑ b, evalPt (genPt G ≫ j) W hx
          (((hf.pullback π₀).basis hWV).repr (((fl₀ (τ, false)).ι i.succ).app W t) b) * d b = val)
      (by
        rintro _ ⟨V, f, hf, W, hW, hWV, t, ht, hx, hxV, k, d, hd, hk, rfl⟩
        exact hA2 i ch V f hf W hW hWV t ht hx hxV k d hd hk)
      (by
        rintro _ _ ⟨V, f, hf, W, hW, hWV, t, ht, hx, hxV, k, d, hd, hk, rfl⟩
          ⟨V', f', hf', W', hW', hWV', t', ht', hx', hxV', k', d', hd', hk', rfl⟩
        obtain rfl : k = k' := Fin.ext (by omega)
        have hx'' : ⊤ ≤ (genPt G ≫ j) ⁻¹ᵁ (W ⊓ W') := fun p hp => ⟨hx hp, hx' hp⟩
        have hxx : ⊤ ≤ ((genPt G ≫ jG) ≫ jB) ⁻¹ᵁ (V ⊓ V') := fun p hp => ⟨hxV hp, hxV' hp⟩
        obtain ⟨s, hs⟩ := coord_rel π₀ (fl₀ _) _ _ hz i _ hf hf' hW hW' hWV hWV' t t' ht ht' hx hx' hx'' hxx
        have e0 := hA1 i.castSucc V f hf _ (inf_le_left.trans hWV) s hx'' hxV k d hd (by
          rw [Fin.val_castSucc]; omega)
        exact ((value_eq (hut V' f' hf' hxV') (hui V' f' hf' hxV') (hT V V' f f' hf hf' hxV hxV' hxx) hs hd hd').trans
          ((congrArg (_ + ·) e0).trans (add_zero _))).symm)
    choose r hr' using key
    refine ⟨r, fun _ ch V f hf W hW hWV t ht hx hxV k d hd => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · exact hA1 i.succ V f hf W hWV t hx hxV k d hd hk
    · exact hr' ch _ ⟨V, f, hf, W, hW, hWV, t, ht, hx, hxV, k, d, hd, hk, rfl⟩
  · have key := fun ch : (((fl₀ (τ, true)).root i).pull j).ι => exists_unit
      (fun val : G.functionField => ∃ (V : Bs.Opens) (f : _ → Γ(E (τ, true), V)) (hf : IsFrame f) (W : Y₀.Opens)
        (hW : W ≤ (ch PUnit.unit).U) (hWV : W ≤ π₀ ⁻¹ᵁ V) (t : Γ((fl₀ (τ, true)).F i.succ, W))
        (_ : ((fl₀ (τ, true)).π i).app W t = Twist.resM _ hW ((ch PUnit.unit).e 0))
        (hx : ⊤ ≤ (genPt G ≫ j) ⁻¹ᵁ W) (hxV : ⊤ ≤ ((genPt G ≫ jG) ≫ jB) ⁻¹ᵁ V)
        (w : Sp (DualNumber G.functionField) ⟶ O.s.T.Z.t.G.left)
        (cf : Fin (O.S.Dw.mult (embB D (τ, true))) → G.functionField),
        IsCombAtG O.s.T.Z.t (genPt G ≫ jG ≫ πB ≫ genι O.s.T.Z) (u _ V f hf G.functionField (genPt G ≫ jG) hxV)
          (fun b => evalPt (genPt G ≫ j) W hx
            (((hf.pullback π₀).basis hWV).repr (((fl₀ (τ, true)).ι i.succ).app W t) b)) w ∧
        IsCombAtG O.s.T.Z.t (genPt G ≫ jG ≫ πB ≫ genι O.s.T.Z)
          (fun k => spMap (dualMap φ) ≫ (O.Φ.C c).f0.v (embB D (τ, true)) k) cf w ∧
        cf (Fin.cast hr i) = val)
      (by
        rintro _ ⟨V, f, hf, W, hW, hWV, t, ht, hx, hxV, w, cf, hw, hc, rfl⟩
        obtain ⟨w', cf', hw', hc', h0⟩ := hA2 i ch V f hf W hW hWV t ht hx hxV
        obtain rfl := comb_unique (hut V f hf hxV) hw hw'
        rwa [hvi _ _ _ hc hc'])
      (by
        rintro _ _ ⟨V, f, hf, W, hW, hWV, t, ht, hx, hxV, w, cf, hw, hc, rfl⟩
          ⟨V', f', hf', W', hW', hWV', t', ht', hx', hxV', w', cf', hw', hc', rfl⟩
        have hx'' : ⊤ ≤ (genPt G ≫ j) ⁻¹ᵁ (W ⊓ W') := fun p hp => ⟨hx hp, hx' hp⟩
        have hxx : ⊤ ≤ ((genPt G ≫ jG) ≫ jB) ⁻¹ᵁ (V ⊓ V') := fun p hp => ⟨hxV hp, hxV' hp⟩
        obtain ⟨s, hs⟩ := coord_rel π₀ (fl₀ _) _ _ hz i _ hf hf' hW hW' hWV hWV' t t' ht ht' hx hx' hx'' hxx
        obtain ⟨w₀, d, hw₀, hd, h0⟩ := hA1 i.castSucc V f hf _ (inf_le_left.trans hWV) s hx'' hxV
        rw [coeff_eq (hut V f hf hxV) hv hvi (hT V V' f f' hf hf' hxV hxV' hxx) hs hw hc hw' hc' hw₀ hd, Pi.add_apply,
          h0 (Fin.cast hr i) le_rfl, add_zero])
    choose r hr' using key
    refine ⟨r, fun _ ch V f hf W hW hWV t ht hx hxV => ?_⟩
    obtain ⟨w, cf, hw, hc, h0⟩ := hA1 i.succ V f hf W hWV t hx hxV
    exact ⟨w, cf, hw, hc, hr' ch _ ⟨V, f, hf, W, hW, hWV, t, ht, hx, hxV, w, cf, hw, hc, rfl⟩, fun k hk => h0 k hk⟩
end GlobalTheory.FlagSec

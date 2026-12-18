-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:40:09.0576+00:00
-- url     : https://prove2.me/submissions/26b0e756-05ad-4654-bb17-b73238166922

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleExtensionGenericFibre
import Definitions.hex_b5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeMapEq
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedCubicalSymmetricExtensionNormalB
import Definitions.hex_ad.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalBundlePairingCompatiblePullback
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_d0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalExtendsAndExtendGen
import Definitions.hex_5e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleBaseChangeIsoSemiabelian
import Theorems.hex_1d.hex_d5.Thm_GlobalTheory_WeilIntegral_exists_cubical
import Theorems.hex_a5.hex_1f.Thm_GlobalTheory_WeilIntegral_isGrpPullback_prod
import Theorems.hex_ba.hex_1f.Thm_GlobalTheory_WeilIntegral_cubWeil_eq_of_pull
import Theorems.hex_11.hex_a8.Thm_GlobalTheory_WeilIntegral_lift_left_comm
import Theorems.hex_d2.hex_e5.Thm_GlobalTheory_WeilIntegral_one_left_comm
import Theorems.hex_01.hex_81.Thm_GlobalTheory_WeilIntegral_lift_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c1.hex_83.Thm_GlobalTheory_AbDual_exists_prod_pullback
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_ChTor_unitOn_bijective
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_47.hex_2d.Thm_GlobalTheory_CubeExtension_geometricallyConnected_tensor
import Theorems.hex_a4.hex_7e.Thm_GlobalTheory_CubeExtension_smooth_tensor
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_e1.hex_37.Thm_GlobalTheory_CurveRootGeometry_IsActPull_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_85.hex_4d.Thm_GlobalTheory_EpsWeil_map_unitOn
import Theorems.hex_f1.hex_01.Thm_GlobalTheory_EpsWeil_unitOn_bijective
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_68.hex_71.Thm_GlobalTheory_Ex_Specialise_map_unitOn
import Theorems.hex_90.hex_b9.Thm_GlobalTheory_Ex_Specialise_unitOn_bijective
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_da.hex_aa.Thm_GlobalTheory_FlagLocal_Same_comp
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_06.hex_62.Thm_GlobalTheory_HeckePoint_unitOn_bijective
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_c3.hex_20.Thm_GlobalTheory_IsAffineQuotient_quasiCompact
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_79.hex_c7.Thm_GlobalTheory_LBExtDVR_exists_lineBundle_extension_genericFibre
import Theorems.hex_61.hex_60.Thm_GlobalTheory_LBExtDVR_isOpenImmersion_spMap_fractionRing
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_6c.hex_38.Thm_GlobalTheory_NormalCubeExt_exists_cubical
import Theorems.hex_48.hex_c1.Thm_GlobalTheory_NormalCubeExt_exists_cubical_extension
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_09.hex_40.Thm_GlobalTheory_Retract_quasiCompact
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_24.Thm_GlobalTheory_Serre_IsTensor_quasiCompact
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_comp
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_0e.hex_e6.Thm_GlobalTheory_SimMult_lift_pow
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d5.hex_06.Thm_GlobalTheory_UU_cubWeil_iff_weilIs
import Theorems.hex_d1.hex_c1.Thm_GlobalTheory_UU_existsUnique_cubWeil
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_dc.hex_3d.Thm_GlobalTheory_ZH_EvCrd_lift_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_ad.hex_cf.Thm_GlobalTheory_ZH_TorusPerp_map_unitOn
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral
namespace GlobalTheory.WeilIntegral
theorem _root_.solution (hC : GlobalTheory.Published.CubeTheorem) {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] {G : Over (Sp R)} [GrpObj G] {A : Over (Sp K)} [GrpObj A]
    {φ : A.left ⟶ G.left} (hG : IsSemiAbelian G) (hp : IsGrpPullback A G (spMap (algebraMap R K)) φ)
    (hA : IsAbelianScheme A) {P : LB (A ⊗ A).left} (hP : IsDual A A P) {N : ℕ} {B : Type} [CommRing B] [Algebra R B]
    {x y : SpAlg R B ⟶ G} (hx : x ^ N = 1) (hy : y ^ N = 1) {D C : Type} [CommRing D] [Algebra K D] [CommRing C]
    [Algebra K C] {x' y' : SpAlg K D ⟶ A} (hx' : x' ^ N = 1) (hy' : y' ^ N = 1) {U : Dˣ}
    (hU : Out.WeilIs (A ⊗ A) P (N : ℤ) (T := SpAlg K D) (lift x' 1) (lift 1 y') (unitOn U))
    (g : D →ₐ[K] C) (f : B →+* C) (ex : (spOver g ≫ x').left ≫ φ = spMap f ≫ x.left)
    (ey : (spOver g ≫ y').left ≫ φ = spMap f ≫ y.left) : ∃ U' : Bˣ, g U.val = f U'.val := by
  have hAA := AbelianSchemeGerms.isAbelianScheme_tensor A A hA hA
  have := hAA.comm
  have := hG.comm
  have := hG.smooth
  have := hG.geomConnected
  have := hG.quasiCompact
  have := CubeExtension.smooth_tensor G G
  have := CubeExtension.geometricallyConnected_tensor G G
  have hq : QuasiCompact (G ⊗ G).hom := by
    rw [Over.tensorObj_hom]; infer_instance
  have := LBExtDVR.isOpenImmersion_spMap_fractionRing R K
  obtain ⟨h, h₁, h₂⟩ := exists_prod_pullback hp hp
  have hpp := isGrpPullback_prod hp hp h₁ h₂
  obtain ⟨L, rfl, ⟨c⟩⟩ := exists_cubical hC hAA hP
  obtain ⟨M, hM, iM⟩ := LBExtDVR.exists_lineBundle_extension_genericFibre R K _ _ (G ⊗ G).hom (A ⊗ A).hom h
    inferInstance hq hpp.1 L.L L.isLB
  obtain ⟨L', c', m, rfl, -, hc, -⟩ := NormalCubeExt.exists_cubical_extension (Sp R)
    ((isNormalScheme_iff_pred _).1 inferInstance) (Sp K) (spMap (algebraMap R K)) (G ⊗ G) (A ⊗ A) h hpp L c M hM iM
  have hτ : spMap f ≫ (SpAlg R B).hom = (SpAlg K C).hom ≫ spMap (algebraMap R K) := by
    rw [← Over.w x, ← Category.assoc, ← ex, Category.assoc, hp.1.w, ← Category.assoc, Over.w]
  have o := one_left_comm hp (T := SpAlg R B) (T' := SpAlg K C) (spMap f) hτ
  obtain ⟨ζ, hζ, -⟩ := UU.existsUnique_cubWeil c' (lift_pow hx (one_pow N)) (lift_pow (one_pow N) hy)
  obtain ⟨U', rfl⟩ := EpsWeil.unitOn_bijective.2 ζ
  have k := ((UU.cubWeil_iff_weilIs (c := c) globalFns_holds hAA (lift_pow hx' (one_pow N))
    (lift_pow (one_pow N) hy') _).2 hU).comp (spOver g)
  rw [comp_lift, comp_lift, MonObj.comp_one] at k
  have e := cubWeil_eq_of_pull m hpp hc (T := SpAlg R B) (T' := SpAlg K C) (spMap f) hτ
    (lift_left_comm h₁ h₂ _ ex o) (lift_left_comm h₁ h₂ _ o ey) hζ k
  exact ⟨U', congrArg Units.val (EpsWeil.unitOn_bijective.1
    (((EpsWeil.map_unitOn (g : D →+* C) U).symm.trans e).trans (EpsWeil.map_unitOn f U')))⟩
end GlobalTheory.WeilIntegral

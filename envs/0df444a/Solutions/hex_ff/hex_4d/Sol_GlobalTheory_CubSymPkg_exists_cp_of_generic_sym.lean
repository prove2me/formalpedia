-- Prove2me | solution 1 for GlobalTheory.CubSymPkg.exists_cp_of_generic_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:40:21.511531+00:00
-- url     : https://prove2.me/submissions/5598b3dd-2670-49e9-81c1-168c9f6cb70a

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCubicalRigidifiedExtension
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianSchemeCubicalBundleExistsAndMaps
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSymmetricIffExistsGen
import Definitions.hex_ed.hex_03.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_H0IsIffNonemptyLinearEquiv
import Definitions.hex_6d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfGenericPrincipal
import Definitions.hex_c7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStrOfTrivTheta
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_a1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetryCubicalBundleOfDenseAbelianNormalBaseStatement
import Definitions.hex_2c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalSymmetricStructureOfGenericSymmetri
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4c.hex_c8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_isAbelianScheme_of_proper
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_c6.hex_5d.Thm_GlobalTheory_AbLaw_Cube_exists_normalised
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_8e.hex_15.Thm_GlobalTheory_AbPackage_exists_rigidified_sym
import Theorems.hex_d1.hex_20.Thm_GlobalTheory_AbTriv_exists_normalised
import Theorems.hex_8a.hex_a1.Thm_GlobalTheory_AlgTower_triv_theta
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_DenseCubeExt_exists_cubical
import Theorems.hex_cc.hex_4c.Thm_GlobalTheory_DenseCubeExt_isSymmetric
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_3f.hex_27.Thm_GlobalTheory_GenericAmpleDvr_triv_theta
import Theorems.hex_60.hex_a2.Thm_GlobalTheory_GenericExtend_exists_normalised
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_4d.hex_77.Thm_GlobalTheory_NormMulUniv_exists_normalised
import Theorems.hex_b3.hex_30.Thm_GlobalTheory_NormTheta_exists_normalised
import Theorems.hex_6c.hex_38.Thm_GlobalTheory_NormalCubeExt_exists_cubical
import Theorems.hex_08.hex_07.Thm_GlobalTheory_NormalCubeExt_isSymmetric
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_37.hex_93.Thm_GlobalTheory_PrimCocycle_exists_normalised
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_PsiRelationDescent_exists_normalised
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_c1.hex_24.Thm_GlobalTheory_RigidLinearisation_exists_normalised
import Theorems.hex_37.hex_13.Thm_GlobalTheory_RigidTriv_exists_normalised
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_3b.hex_87.Thm_GlobalTheory_SiegelComparison_isAbelianScheme_of_proper
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_65.hex_80.Thm_GlobalTheory_T_symmetry_cubicalBundle_of_dense_abelian_normal_base
import Theorems.hex_cd.hex_98.Thm_GlobalTheory_ThetaReal_NormMul_exists_normalised
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_01.hex_66.Thm_GlobalTheory_TowerAlg_triv_theta
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_f4.hex_33.Thm_GlobalTheory_UT_PsiPull_exists_normalised
import Theorems.hex_64.hex_fa.Thm_GlobalTheory_UT_PullExp_exists_normalised
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a7.hex_4e.Thm_GlobalTheory_UU_pullIso_isGen
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_36.hex_13.Thm_GlobalTheory_UnitRigidity_exists_normalised
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_57.hex_4c.Thm_GlobalTheory_WeightGen_exists_normalised
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_4a.hex_e4.Thm_GlobalTheory_ZV_symB_iff_exists_gen
import Theorems.hex_a8.hex_69.Thm_GlobalTheory_ZV_symB_iff_sym
import Theorems.hex_fa.hex_db.Thm_GlobalTheory_isSymmetric_iff_exists_gen
import Theorems.hex_bd.hex_94.Thm_GlobalTheory_lawsAndExpansions
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_3a.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_isLB_local
import Theorems.hex_0b.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_of_proper
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CubSymPkg
namespace GlobalTheory.CubSymPkg
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R], ∀ (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → IsProper (pullback.snd G.hom (jK R)) → ∀ L : LB G.left, L.IsLB → Out.Sym ((Over.pullback (jK R)).obj G) (L.pull (pullback.fst G.hom (jK R))) → ∃ P : GlobalTheory.UU.CP G, P.L.L = L := by
  intro R _ _ _ _ _ G _ _ hG hP L hL hS
  have laws : Out.Laws := GlobalTheory.lawsAndExpansions.1.1
  have := hG.smooth
  have := hG.geomConnected
  have : IsPreimmersion (jK R) := IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  have : Flat (jK R) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ (nonZeroDivisors R))
  have : IsDominant (jK R) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective R (FractionRing R))).le.trans bot_le)⟩
  have : QuasiCompact (jK R) :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))))
  have hN : Geo.Tor.IsNormalScheme (Sp R) := GlobalTheory.ZJ.isNormalScheme_sp R
  let A := (Over.pullback (jK R)).obj G
  let F : A.left ⟶ G.left := pullback.fst G.hom (jK R)
  have gp : IsGrpPullback A G (jK R) F := isGrpPullback_pullback G (jK R)
  have hsA : IsSemiAbelian A := Geo.Tor.IsSemiAbelian.pullback (jK R) G hG
  have : IsProper A.hom := hP
  have hA : IsAbelianScheme A := Geo.Tor.AbelianSchemeGerms.isAbelianScheme_of_proper A hsA
  have hM : (L.pull F).IsLB := pull_isLB hL F

  obtain ⟨rA, hrA⟩ := DVR.exists_gen_of_isLB_local _ (pull_isLB hM (eSec A))
  let LA : RigLB A := ⟨L.pull F, rA, hM, hrA⟩
  obtain ⟨t, ht⟩ := GlobalTheory.GenericAmpleDvr.triv_theta hA hM
  obtain ⟨t', ht', hn⟩ := AbLaw.Cube.exists_normalised hM t ht
  let cA : CubicalStr A LA := AbLaw.Cube.cubicalOfNormalised laws.globalFns hA LA t' ht' hn
  obtain ⟨s₀, hs₀⟩ := (GlobalTheory.ZV.symB_iff_exists_gen _).1 ((GlobalTheory.ZV.symB_iff_sym hM).2 hS)
  obtain ⟨s₁, hs₁, hr₁⟩ := GlobalTheory.AbPackage.exists_rigidified_sym hM s₀ hs₀
  have symA : LA.IsSymmetric := (GlobalTheory.isSymmetric_iff_exists_gen _ A LA).2 ⟨s₁, hs₁, hr₁⟩

  obtain ⟨r, hr⟩ := DVR.exists_gen_of_isLB_local _ (pull_isLB hL (eSec G))
  let L' : RigLB G := ⟨L, r, hL, hr⟩
  have hw : PGen (GlobalTheory.UU.pullIso L F) := (isGen_iff _).1 (GlobalTheory.UU.pullIso_isGen hL F)
  obtain ⟨c', -⟩ := GlobalTheory.DenseCubeExt.exists_cubical (L := LA) hN gp cA L' hw
  obtain ⟨s, hs, hrs⟩ := (GlobalTheory.isSymmetric_iff_exists_gen _ G L').1
    (GlobalTheory.DenseCubeExt.isSymmetric (L := LA) hN gp L' hw symA)
  exact ⟨⟨L', c', s, hs, hrs, GlobalTheory.T.symmetry_cubicalBundle_of_dense_abelian_normal_base hN (jK R) G A F gp laws.globalFns hA L' c' s hs hrs⟩, rfl⟩
end GlobalTheory.CubSymPkg

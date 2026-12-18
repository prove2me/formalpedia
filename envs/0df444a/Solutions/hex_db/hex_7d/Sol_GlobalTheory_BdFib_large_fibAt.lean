-- Prove2me | solution 1 for GlobalTheory.BdFib.large_fibAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:22.80607+00:00
-- url     : https://prove2.me/submissions/b1a0c880-b916-4ada-80b6-ba7653c69cae

import Mathlib
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamGramPosSemidef
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_6a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCoordLat
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFull
import Definitions.hex_dd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieBasisSmoothCommGroupSchemeField
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointTangentBaseChange
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisIntegralChangeStatement
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_6f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamily
import Definitions.hex_17.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubicalWeilPairingTorsionConstHolomorphicFamily
import Definitions.hex_d8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRiemannFormPeriodChartGenericFibre
import Definitions.hex_ff.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointDefinedOverNumberFieldStatement
import Definitions.hex_2a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointFibreOverNumberFieldStatement
import Definitions.hex_99.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibreOfNumberFieldPointStatement
import Definitions.hex_ac.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreChangeOfPolarizedFieldStatement
import Definitions.hex_8a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCharacterRankEqTorusRankStatement
import Definitions.hex_d5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelAfterExtensionStatement
import Definitions.hex_a7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelLocalizationTransferStatement
import Definitions.hex_04.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartTangentSurjectionStatement
import Definitions.hex_f6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapCochainFrameIndependenceStatement
import Definitions.hex_a7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianIntegralModelTangentStatement
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainFrameExtendsIntegrallyStatement
import Definitions.hex_7a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralTangentCoefficientsIntegralStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLieBasisComparisonStatement
import Definitions.hex_83.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCoverTorusSplitStatement
import Definitions.hex_86.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEmbeddingClosedAllFibresStatement
import Definitions.hex_60.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionOpenLocusStatement
import Definitions.hex_fd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointLiftsAlongFiniteStatement
import Definitions.hex_38.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundTorusPointsStatement
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormConjugatePointsStatement
import Definitions.hex_6a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizationAtPointStatement
import Definitions.hex_0a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBoundStatement
import Definitions.hex_05.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialMapHolomorphicUniformizationStatement
import Definitions.hex_99.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialChartDerivativeBoundStatement
import Definitions.hex_41.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeFieldUniformBase
import Theorems.hex_09.hex_50.Thm_GlobalTheory_BdFib_exists_hasModel
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_a6.hex_e3.Thm_GlobalTheory_BdFib_Large_of_point
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_d7.hex_87.Thm_GlobalTheory_Specialise_Specializes_of_point
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_08.hex_f1.Thm_GlobalTheory_T_algebraic_point_defined_over_number_field
import Theorems.hex_60.hex_ff.Thm_GlobalTheory_T_algebraic_point_fibre_over_number_field
import Theorems.hex_4d.hex_c0.Thm_GlobalTheory_T_exists_fibre_of_number_field_point
import Theorems.hex_44.hex_c9.Thm_GlobalTheory_T_fibre_change_of_polarized_field
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_5b.hex_d6.Thm_GlobalTheory_TraitDataOfIntrinsic_map_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BdFib
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) (x : ToroidalCompactificationData s)
namespace GlobalTheory.BdFib
theorem _root_.solution (p2 : Hypotheses2) (pH : HypothesesH) (y : Sp Qb ⟶ gen s.T.Z) : Large y fun K _ _ yK =>
    ∃ (φ : Fib K) (m : CubeMap φ.G s.T.Z.t.G), FibAt s.T.Z.t (yK ≫ genι s.T.Z) φ m ∧ HasModel φ.P.A := by
  obtain ⟨K₀, _, _, io₀, y₀, φ, m, hy, hφ⟩ : ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀) (io₀ : K₀ →+* Qb)
      (y₀ : Sp K₀ ⟶ gen s.T.Z) (φ : Fib K₀) (m : CubeMap φ.G s.T.Z.t.G),
      spMap io₀ ≫ y₀ = y ∧ FibAt s.T.Z.t (y₀ ≫ genι s.T.Z) φ m := by
    by_cases hb : y (IsLocalRing.closedPoint Qb) ∈ genBd s.T.Z
    · exact GlobalTheory.T.algebraic_point_fibre_over_number_field _ _ _ _ _ _ _ _ _ s.T y hb
    · have hp := isProper_genStr s.T.Z
      obtain ⟨K₀, _, _, io₀, y₀, hy⟩ := GlobalTheory.T.algebraic_point_defined_over_number_field κ.c.F _ (genStr s.T.Z) inferInstance y
      obtain ⟨φ, m, hφ⟩ := GlobalTheory.T.exists_fibre_of_number_field_point _ _ _ _ _ _ s.T.Z K₀ y₀ fun h => hb (by
        rw [← hy]
        exact (Scheme.Hom.comp_apply (spMap io₀) y₀ _).symm ▸
          (congrArg y₀ (Subsingleton.elim (α := PrimeSpectrum K₀) _ _) ▸ h :))
      exact ⟨K₀, _, inferInstance, io₀, y₀, φ, m, hy, hφ⟩
  obtain ⟨K₁, _, _, j₁, hM⟩ := exists_hasModel p2 pH K₀ φ.P
  letI := j₁.toAlgebra
  letI := io₀.toAlgebra
  haveI : Algebra.IsAlgebraic K₀ K₁ := Algebra.IsAlgebraic.tower_top (K := ℚ) K₀
  haveI : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  let io₁ : K₁ →ₐ[K₀] Qb := IsAlgClosed.lift
  have e₁ : (io₁ : K₁ →+* Qb).comp j₁ = io₀ := RingHom.ext fun a => io₁.commutes a
  refine Large.of_point (io₁ : K₁ →+* Qb) (spMap j₁ ≫ y₀) ?_ fun K _ _ io j _ => ?_
  · rw [← hy, ← e₁, ← Category.assoc, ← Spec.map_comp]
    rfl
  obtain ⟨Q, ψ, hQ⟩ := exists_isPolFibre abelianSchemeLaws_all.1.polBaseChange (j.comp j₁) φ.P
  obtain ⟨φ', m', χ, ψ', rfl, -, h₁, -⟩ := GlobalTheory.T.fibre_change_of_polarized_field _ _ _ _ K₀ K (j.comp j₁) _ φ m hφ Q ψ hQ
  refine ⟨φ', m', ?_, hM K j _ ψ hQ.2.1⟩
  have e : (spMap j ≫ spMap j₁ ≫ y₀) ≫ genι s.T.Z = spMap (j.comp j₁) ≫ y₀ ≫ genι s.T.Z := by
    rw [← Category.assoc (spMap j), ← Spec.map_comp, Category.assoc]
    rfl
  exact e ▸ h₁
end GlobalTheory.BdFib

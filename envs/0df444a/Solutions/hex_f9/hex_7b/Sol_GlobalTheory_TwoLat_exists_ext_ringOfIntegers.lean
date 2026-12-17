-- Prove2me | solution 1 for GlobalTheory.TwoLat.exists_ext_ringOfIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:11:15.927389+00:00
-- url     : https://prove2.me/submissions/71a89d57-e35f-4713-ae38-3e6008b44882

import Mathlib
import Definitions.hex_b2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrBasis
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocGrLat
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_d8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusCyclotomicPoint
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveModuleRankGenericSpread
import Definitions.hex_bd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliTangentFrameBaseChange
import Definitions.hex_81.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisIntegerAction
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectorEigenDecomposition
import Definitions.hex_b7.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisActionOnModel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyConnectedComponentGenericFibre
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_42.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointOverGeometricBasePoint
import Definitions.hex_d2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartSectionBound
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_c3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelNormalSchemeExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_80.hex_93.Thm_GlobalTheory_FlagChain_IsCov_comp
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_dd.hex_bb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateUniformizationInput_IsFracImage_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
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
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_89.hex_26.Thm_GlobalTheory_ShFam_Descent_Val_comp
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_TraitOrder_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwoLat
open GlobalTheory.ShFam.Pad.Guard Matrix
namespace GlobalTheory.TwoLat
theorem _root_.solution (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [CharZero K]
    (χ : 𝓞 F →+* K) : ∃ φ : F →+* K, φ.comp (algebraMap (𝓞 F) F) = χ := by
  have hinj : Function.Injective χ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    have ha0 : (a : F) ≠ 0 := fun h => h0 (RingOfIntegers.coe_eq_zero_iff.1 h)
    obtain ⟨y, hy0, hyi⟩ := exists_integral_multiples ℤ ℚ ({((a : F))⁻¹} : Finset F)
    let b : 𝓞 F := ⟨y • (a : F)⁻¹, hyi _ (Finset.mem_singleton_self _)⟩
    have hb : ((y : ℤ) : 𝓞 F) = a * b := by
      apply RingOfIntegers.ext
      show ((y : 𝓞 F) : F) = (a : F) * (y • (a : F)⁻¹)
      rw [zsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ ha0, mul_one]
      push_cast
      rfl
    have h2 := congrArg χ hb
    rw [map_intCast, map_mul, ha, zero_mul] at h2
    exact hy0 (Int.cast_eq_zero.1 h2)
  exact ⟨IsFractionRing.lift hinj, RingHom.ext fun a => IsFractionRing.lift_algebraMap hinj a⟩
end GlobalTheory.TwoLat

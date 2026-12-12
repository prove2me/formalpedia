-- Prove2me | solution 1 for GlobalTheory.CMLiePeriod.exists_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:04:04.008158+00:00
-- url     : https://prove2.me/submissions/b0360d22-cf3f-4049-a5b1-f20a2b354e0e

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfSurjective
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivDescendsToNumberField
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
import Definitions.hex_aa.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormPowSixMulDiscriminantClassInv
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_fa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemeLieBasisInvariants
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurvesOfWeierstrassCurves
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_80.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodRatioAlgebraic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_5e.hex_ab.Thm_GlobalTheory_CMData_exists_field
import Theorems.hex_f1.hex_66.Thm_GlobalTheory_CM_exists_coord
import Theorems.hex_09.hex_e7.Thm_GlobalTheory_ChartCmp_Coord_exists_coord
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_CommonField_Curve_isTangent
import Theorems.hex_3a.hex_16.Thm_GlobalTheory_CommonField_exists_field
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_19.hex_27.Thm_GlobalTheory_DatumCoord_exists_coord
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_af.hex_8c.Thm_GlobalTheory_DiscClass_latDisc_eq_of_mul
import Theorems.hex_c4.hex_40.Thm_GlobalTheory_EllipticHom_exists_coord
import Theorems.hex_f2.hex_91.Thm_GlobalTheory_EquivDesc_exists_coord
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_Ex_StepInh_exists_coord
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieLiftsTangentReduction_IsGtTangent_isTangent
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_c0.hex_1e.Thm_GlobalTheory_IsBig_of_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_dd.hex_7a.Thm_GlobalTheory_KeyGeneric_exists_field
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_MatchRigid_rigid
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_NormGlue_exists_coord
import Theorems.hex_42.hex_e1.Thm_GlobalTheory_OneBasis_UnitTerm_exists_coord
import Theorems.hex_53.hex_5a.Thm_GlobalTheory_PELPeriod_exists_coord
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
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
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_04.hex_bc.Thm_GlobalTheory_SectionsDescent_exists_coord
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_f5.hex_ae.Thm_GlobalTheory_TorsionGalois_exists_field
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_WeierstrassCurve_exists_polAV_invariants
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_49.hex_ce.Thm_GlobalTheory_ZJ_Core_exists_coord
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_50.hex_08.Thm_GlobalTheory_polBaseChange_holds
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMLiePeriod
namespace GlobalTheory.CMLiePeriod
theorem _root_.solution (K : Type) [Field K] [NumberField K] (io : K →+* ℂ) (h2 : Module.finrank ℚ K = 2)
    (hio : ¬ ComplexEmbedding.IsReal io) (Λ₀ : PeriodPair) (Ω₀ : ℂ) (hΛ₀ : GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.IsLatOf io 1 Λ₀)
    (hΩ : Ω₀ ^ 12 = latDisc Λ₀) :
    ∃ (P₀ : Out.PolAV (Sp Qb)) (t₀ : epsR Qb ⟶ P₀.A) (P : Out.PolAV (Sp ℂ)) (ψ : P.A.left ⟶ P₀.A.left) (t : epsR ℂ ⟶ P.A)
      (w : HolUnif P.A P.L P.g) (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : w.Λ → ℂ) (ev : (Fin P.g → ℂ) →ₗ[ℂ] ℂ)
      (x : Fin P.g → ℂ) (c : ℂ), IsTangent t₀ ∧ IsGrpPullback P.A P₀.A (spMap (algebraMap Qb ℂ)) ψ ∧
      IsVecOver (algebraMap Qb ℂ) ψ t₀ t ∧ w.IsAH Hm χ ∧ (∀ (k : ℕ) θ, w.IsThetaFn Hm χ k θ → ∃ s, w.IsFnPow k s θ) ∧
      w.IsDiff x t ∧ ev x = 1 ∧ (∀ l ∈ w.Λ, ∃ a : 𝓞 K, ev l = c * io a) ∧ c ≠ 0 ∧ IsAlgebraic ℚ (Ω₀ / c) := by
  obtain ⟨M, hM, -, hW⟩ := CMData.exists_field h2 io hio
  obtain ⟨W, hΔ, hW⟩ := hW 1
  have hle : M ≤ algebraicClosure ℚ ℂ := fun x hx =>
    mem_algebraicClosure_iff.2 (((IntermediateField.isAlgebraic_iff (x := (⟨x, hx⟩ : M))).1 (Algebra.IsAlgebraic.isAlgebraic _)))
  let j : 𝓞 M →+* Qb := (IntermediateField.inclusion hle).toRingHom.comp (algebraMap (𝓞 M) M)
  obtain ⟨P₀, t₀, hg, hb, -, hfib⟩ := WeierstrassCurve.exists_polAV_invariants Qb (W.map j) (by
    rw [WeierstrassCurve.map_Δ]; exact hΔ.map j)
  obtain ⟨P, ψ, hP⟩ := exists_isPolFibre polBaseChange_holds (algebraMap Qb ℂ) P₀
  obtain ⟨t, ht, -⟩ := existsUnique_isVecOver hP.2.1.1 t₀
  have ht₀ : IsTangent t₀ := hb.1 0
  obtain ⟨rig, hrig⟩ := P.rigid
  obtain ⟨w, Hm, χ, -, hAH, -, hd, -, -, hsec, -⟩ := thetaUnifAV_all P rig hrig
  obtain ⟨x, hx, -⟩ := hd t (ht.isTangent hP.2.1 ht₀)
  obtain ⟨hx0, L, hL, h4, -, hD⟩ := hfib _ P ψ t w x hP ht hx
  rw [WeierstrassCurve.map_c₄] at h4
  rw [WeierstrassCurve.map_Δ] at hD
  obtain ⟨c, hc, hLc⟩ := hW L h4 hD
  obtain ⟨ev, hev, hev1⟩ := EllipticHom.exists_coord (hP.1.trans hg) hx0
  refine ⟨P₀, t₀, P, ψ, t, w, Hm, χ, ev, x, c, ht₀, hP.2.1, ht, hAH, fun k θ h => ((hsec k).2 θ h).exists, hx, hev1,
    fun l hl => ?_, hc, ?_⟩
  · obtain ⟨a, ha, e⟩ := (hLc (ev l)).1 ((hL _).2 (by rwa [hev]))
    obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    exact ⟨b, e⟩
  · have h12 := DiscClass.latDisc_eq_of_mul Λ₀ L c hc fun z => by
      rw [hLc, ← SetLike.mem_coe, hΛ₀]
      constructor
      · rintro ⟨a, ha, e⟩
        exact ⟨a, ha, (mul_left_cancel₀ hc e).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
    refine IsAlgebraic.of_pow (n := 12) (by norm_num) ?_
    have e : (Ω₀ / c) ^ 12 = algebraMap Qb ℂ (j W.Δ) := by
      rw [hD, div_pow, hΩ, h12, mul_div_cancel_left₀ _ (pow_ne_zero _ hc)]
      rfl
    rw [e]
    exact mem_algebraicClosure_iff.1 (j W.Δ).2
end GlobalTheory.CMLiePeriod

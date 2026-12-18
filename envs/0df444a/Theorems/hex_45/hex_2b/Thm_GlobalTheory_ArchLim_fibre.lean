-- Prove2me | Theorems.hex_45.hex_2b.Thm_GlobalTheory_ArchLim_fibre
-- name    : GlobalTheory.ArchLim.fibre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T07:03:34.216564+00:00
-- url     : https://prove2.me/theorems/452b0623-78a3-5534-98c5-c6a17c8ac74a
-- title:
--   Arch Lim: fibre
-- statement:
--   The Arch Lim construction uses the fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermTendstoZero.lean#L133-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermTendstoZero.lean#L133-L184

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_a8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUnique
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsForm
import Definitions.hex_fa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatLinearCombination
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberGlobalSectionEqSumCycle
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_30.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormIntegrablePoincareStatement
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothClosureReducedSubschemeMapStatement
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChartLiftBisStatement
import Definitions.hex_a0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixPullbackCellStatement
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeIntegralDensityStatement
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityChartFormulaStatement
import Definitions.hex_27.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityIntegralLinearCombinationStatement
import Definitions.hex_22.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityPushforwardIntegralStatement
import Definitions.hex_64.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignedDensityPartitionStatement
import Definitions.hex_a9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityCurvatureBoundStatement
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicFrameNearBoundaryStatement
import Definitions.hex_fa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenCurvatureTendstoHodgeStatement
import Definitions.hex_15.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSecondChernHodgeVanishesStatement
import Definitions.hex_bb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingNormBoundStatement
import Definitions.hex_fb.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingRestrictSubvarietyStatement
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSectionDifferenceBoundStatement
import Definitions.hex_28.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPotentialSectionBoundedStatement
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactProjectiveAnalyticStatement
import Definitions.hex_a8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundaryStrataSubvarietyStatement
import Definitions.hex_23.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryIntegralOffStrataStatement
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularIntegralBoundaryPotentialStatement
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTermTendstoZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f3.hex_66.Thm_GlobalTheory_ArcQ_TanPart_IsMul_pull
import Theorems.hex_97.hex_b2.Thm_GlobalTheory_CommonField_HomOf_fibre
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_DRFlag_IntStep_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_3d.hex_e4.Thm_GlobalTheory_DetExtendZero_IsExtValue_map
import Theorems.hex_e5.hex_14.Thm_GlobalTheory_DetLine_FromGeneric_IsVal_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_d5.hex_f0.Thm_GlobalTheory_FlagLocal_Same_pull
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_45.hex_bc.Thm_GlobalTheory_LevelUnique_fibre
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f4.hex_98.Thm_GlobalTheory_NefCurveTest_CurveTest_pull
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_15.hex_87.Thm_GlobalTheory_ShFam_Cell_InCell_map
import Theorems.hex_fb.hex_cb.Thm_GlobalTheory_ShFam_Descent_Rep_map
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_ShFam_Descent_Val_map
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_26.hex_63.Thm_GlobalTheory_TUniq_Compat_fibre
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_29.hex_ea.Thm_GlobalTheory_UT_SumV_fibre
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
open GlobalTheory.Cartier GlobalTheory.Published GlobalTheory.VdmWd
open GlobalTheory GlobalTheory.ArchLim
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k}

theorem GlobalTheory.ArchLim.fibre (r e : ℕ) : ∃ t : ℝ, ∀ (k : Type) [CommRing k] (B Y : Scheme.{0}) [IsIntegral B] [IsIntegral Y] (q : B ⟶ Sp k)
    (p : Y ⟶ Sp k) (π : Y ⟶ B) (w : π ≫ q = p) (E : B.Modules) (h : VMetric q E r) (H : h.IsCInf) (N : HermLB q)
    (fl : Vert.Flag ((Scheme.Modules.pullback π).obj E) r) (L : Option (Fin r) → HermLB p),
    IsArithVar q (e + 2) → IsArithVar p (e + 2 + r.choose 2) → π (genericPoint Y) = genericPoint B →
    IsFlagBundle π (fun _ : Unit => E) (fun _ => r) (fun _ => fl) → (L none).Isometric (N.pull π w) →
    (∀ i, (L (some i)).Isometric (VMetric.grLB fl i (H.pull π w))) →
    ∀ (I : Type) [Fintype I] (c : I → ℝ) (m : I → Option (Fin r) → ℤ),
    ∑ j, c j • lin (fun o => (m j o : ℝ)) ^ (e + 2 + r.choose 2) = vdmPol r e → ∀ (σ : k →+* ℂ) (f : CxPts q σ → ℝ),
    Measurable f → (∀ j, ((comb L (m j)).φ σ).ChernIntegrableOn (e + 2 + r.choose 2) Set.univ
      fun v => f (PtsOver.map π w (spMap σ) v)) →
    ∑ j, c j * ((comb L (m j)).φ σ).chernInt (e + 2 + r.choose 2) Set.univ (fun v => f (PtsOver.map π w (spMap σ) v)) =
      densInt (fun ch y => t * secondChernDensityOfMetric (h.met σ) (N.φ σ) e ch y) f := by sorry

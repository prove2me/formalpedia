-- Prove2me | solution 1 for GlobalTheory.IrrAn.analyticAt_valR_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:46:08.223488+00:00
-- url     : https://prove2.me/submissions/aaca8eba-1edb-40a1-8513-2217052e2fc4

import Mathlib
import Definitions.hex_91.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnOfHoloOn
import Definitions.hex_3d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePrimeComplexCoordinateRing
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_13.hex_95.Thm_GlobalTheory_AmpleSpread_exists_basicOpen_le
import Theorems.hex_17.hex_19.Thm_GlobalTheory_ArInt_Model_IsConst_pow
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_f3.hex_57.Thm_GlobalTheory_CurveDens_IsDens_congr
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_c2.hex_4a.Thm_GlobalTheory_HermLB_Isometric_pow
import Theorems.hex_ea.hex_99.Thm_GlobalTheory_HolHom_le_preimage_iff
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_pow
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_e6.hex_9e.Thm_GlobalTheory_KS_PtDual_le_preimage_iff
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_12.hex_c0.Thm_GlobalTheory_MixDens_IsDens_congr
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_4d.hex_1e.Thm_GlobalTheory_Weight_StrictPos_pow
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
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
open GlobalTheory.IrrAn
open scoped GlobalTheory.AffinePoints
noncomputable section
open GlobalTheory GlobalTheory.IrrAn
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
variable {Y : Scheme.{0}} {W : Y.Opens}
namespace GlobalTheory.IrrAn
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hW : IsAffineOpen W) {s : E → (Sp ℂ ⟶ Y)} {v : E} (hs : ∀ w, ⊤ ≤ s w ⁻¹ᵁ W)
    (hd : ∀ a : Γ(Y, W), AnalyticAt ℂ (fun w => valR (s w) W a) v) {U : Y.Opens} (f : Γ(Y, U))
    (hv : ⊤ ≤ s v ⁻¹ᵁ U) : AnalyticAt ℂ (fun w => valR (s w) U f) v := by
  obtain ⟨g, hgU, hg⟩ := hW.exists_basicOpen_le (V := U) ⟨_, (le_preimage_iff _ U).1 hv⟩
    ((le_preimage_iff _ W).1 (hs v))
  have hg0 : valR (s v) W g ≠ 0 :=
    ((le_preimage_basicOpen_iff _ (hs v) g).1 ((le_preimage_iff _ _).2 hg)).ne_zero
  have := hW.isLocalization_basicOpen g
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g ((Y.presheaf.map (homOfLE hgU).op).hom f)
  refine ((hd a).div ((hd g).pow n) (pow_ne_zero n hg0)).congr ?_
  filter_upwards [(hd g).continuousAt.eventually_ne hg0] with w hw
  have hy : ⊤ ≤ s w ⁻¹ᵁ Y.basicOpen g :=
    (le_preimage_basicOpen_iff _ (hs w) g).2 (isUnit_iff_ne_zero.2 hw)
  have h1 := congrArg (valR (s w) (Y.basicOpen g)) ha
  rw [GlobalTheory.Points.valR_mul _ _ hy, GlobalTheory.Points.valR_pow _ _ hy, GlobalTheory.Points.valR_res _ hgU hy] at h1
  have h2 : ∀ t : Γ(Y, W), valR (s w) (Y.basicOpen g) (algebraMap Γ(Y, W) Γ(Y, Y.basicOpen g) t) =
      valR (s w) W t := fun t => GlobalTheory.Points.valR_res _ (Y.basicOpen_le g) hy t
  rw [h2, h2] at h1
  exact ((eq_div_iff (pow_ne_zero n hw)).2 h1).symm
end GlobalTheory.IrrAn

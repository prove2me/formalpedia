-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.BdFin.exists_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T06:33:02.343115+00:00
-- url     : https://prove2.me/submissions/6f2ea49a-6555-4015-8d5c-ced80cf06c4b

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Definitions.hex_64.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedFiniteNormAlmostAll
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_d3.hex_11.Thm_Formalism_HC_Der_exists_lift
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e1.hex_ff.Thm_GlobalTheory_AbelianImage_exists_lift
import Theorems.hex_bf.hex_11.Thm_GlobalTheory_AbelianLift_exists_lift
import Theorems.hex_84.hex_a7.Thm_GlobalTheory_AdLat_Translate_exists_bound
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_39.hex_49.Thm_GlobalTheory_AlgTower_exists_lift
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_7b.hex_88.Thm_GlobalTheory_ArcLocus_mem_range_j
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_ce.hex_de.Thm_GlobalTheory_CMSpreadCompare_exists_lift
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_CM_FamCompare_exists_bound
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_9c.hex_8a.Thm_GlobalTheory_CompHt_FlagBasis_exists_lift
import Theorems.hex_1f.hex_70.Thm_GlobalTheory_CosetCrit_exists_lift
import Theorems.hex_db.hex_58.Thm_GlobalTheory_CotUniv_exists_lift
import Theorems.hex_32.hex_77.Thm_GlobalTheory_CoverGlue_exists_lift
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_DRFlag_IntStep_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_36.hex_37.Thm_GlobalTheory_Degen_FormOnto_exists_lift
import Theorems.hex_34.hex_39.Thm_GlobalTheory_DenseBasis_exists_lift
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_Ex_ArcLift_exists_lift
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_Ex_QStr_exists_lift
import Theorems.hex_cb.hex_7d.Thm_GlobalTheory_Ex_RecPeriods_exists_lift
import Theorems.hex_00.hex_bd.Thm_GlobalTheory_Ex_StepInh_exists_lift
import Theorems.hex_7d.hex_6c.Thm_GlobalTheory_ExtLB_exists_lift
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_FibreLinInd_exists_lift
import Theorems.hex_90.hex_0a.Thm_GlobalTheory_FlagEmb_CellClosed_exists_lift
import Theorems.hex_70.hex_53.Thm_GlobalTheory_FlagEmb_LeftInv_change
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
import Theorems.hex_5f.hex_f5.Thm_GlobalTheory_FlagTan_exists_lift
import Theorems.hex_0e.hex_bd.Thm_GlobalTheory_FockCompare_RealChart_exists_chart
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_6d.hex_5e.Thm_GlobalTheory_FrameCmp_exists_lift
import Theorems.hex_02.hex_f5.Thm_GlobalTheory_FrameEval_ChartCover_exists_lift
import Theorems.hex_6f.hex_e9.Thm_GlobalTheory_FrameGen_exists_lift
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_FrameLift_exists_lift
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Frames_ChartCover_exists_lift
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_e1.hex_06.Thm_GlobalTheory_FullDescent_exists_lift
import Theorems.hex_87.hex_3a.Thm_GlobalTheory_GenericExtend_exists_lift
import Theorems.hex_ad.hex_ec.Thm_GlobalTheory_GenericHom_exists_lift
import Theorems.hex_95.hex_63.Thm_GlobalTheory_GenericPol_exists_lift
import Theorems.hex_e5.hex_34.Thm_GlobalTheory_GroupGlue_exists_lift
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_66.hex_54.Thm_GlobalTheory_HasFields_exists_lift
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_4c.hex_ff.Thm_GlobalTheory_IsoDesc_exists_lift
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_db.hex_a1.Thm_GlobalTheory_KeyKa_KaHol_exists_chart
import Theorems.hex_ba.hex_3c.Thm_GlobalTheory_LN_ArcClause_exists_lift
import Theorems.hex_a6.hex_63.Thm_GlobalTheory_LevelCompare_exists_lift
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_LineNorm_Glue_IsChart_pull
import Theorems.hex_04.hex_28.Thm_GlobalTheory_LineNorm_Good_change
import Theorems.hex_18.hex_e6.Thm_GlobalTheory_LineNorm_Good_nsmul
import Theorems.hex_43.hex_05.Thm_GlobalTheory_LocM_Mdl_exists_chart
import Theorems.hex_5e.hex_ab.Thm_GlobalTheory_LocM_Per_exists_lift
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_af.hex_cb.Thm_GlobalTheory_LogDR_exists_chart
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_2d.hex_dd.Thm_GlobalTheory_Models_Cpt_Above_exists_lift
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_12.hex_24.Thm_GlobalTheory_OneBasis_Calc_exists_lift
import Theorems.hex_57.hex_25.Thm_GlobalTheory_OneBasis_Places_exists_lift
import Theorems.hex_53.hex_30.Thm_GlobalTheory_PointDescent_exists_lift
import Theorems.hex_a9.hex_21.Thm_GlobalTheory_PointQuot_exists_lift
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_4f.hex_b9.Thm_GlobalTheory_QuasiAffineTorus_exists_lift
import Theorems.hex_80.hex_3a.Thm_GlobalTheory_RelExp_exists_lift
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_a2.hex_af.Thm_GlobalTheory_SS_ArcInf_exists_lift
import Theorems.hex_ae.hex_a9.Thm_GlobalTheory_SS_CompatCrit_mem_range_j
import Theorems.hex_67.hex_44.Thm_GlobalTheory_SS_Dil_exists_lift
import Theorems.hex_c0.hex_b4.Thm_GlobalTheory_SS_FinUnion_mem_range_j
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_c4.hex_a8.Thm_GlobalTheory_SS_OrdProd_exists_lift
import Theorems.hex_2c.hex_5a.Thm_GlobalTheory_SS_Ord_mem_range_j
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_SS_PowLocus_exists_lift
import Theorems.hex_fb.hex_dc.Thm_GlobalTheory_SS_Smoothening_exists_lift
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_SS_Weight_exists_lift
import Theorems.hex_35.hex_f7.Thm_GlobalTheory_SW_Lev_exists_lift
import Theorems.hex_87.hex_ee.Thm_GlobalTheory_SW_SiegelSum_exists_bound
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_2c.hex_76.Thm_GlobalTheory_SecLiftClosed_exists_lift
import Theorems.hex_4f.hex_b2.Thm_GlobalTheory_SecLift_exists_lift
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_SecLimit_exists_lift
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_f9.hex_55.Thm_GlobalTheory_SemiAbelianDescent_exists_lift
import Theorems.hex_73.hex_95.Thm_GlobalTheory_SerreLemma_exists_lift
import Theorems.hex_a1.hex_4c.Thm_GlobalTheory_ShFam_EigLoc_exists_chart
import Theorems.hex_0f.hex_92.Thm_GlobalTheory_ShFam_OpenReg_exists_lift
import Theorems.hex_47.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_exists_chart
import Theorems.hex_63.hex_c0.Thm_GlobalTheory_SharpPull_exists_lift
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SpecialTorsion_exists_lift
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_Specialise_exists_lift
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TUniq_exists_lift
import Theorems.hex_1d.hex_41.Thm_GlobalTheory_TameResidue_exists_lift
import Theorems.hex_4e.hex_86.Thm_GlobalTheory_ThetaDictCompare_exists_lift
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_ThetaExtend_exists_lift
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_bc.hex_9d.Thm_GlobalTheory_TorsionGenus_exists_lift
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_08.hex_be.Thm_GlobalTheory_TorsionTranslate_exists_lift
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_ea.hex_02.Thm_GlobalTheory_TorusLift_exists_lift
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_a7.hex_93.Thm_GlobalTheory_TripleGlue_exists_lift
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_TrueGeo_Base_isEqn_eqn
import Theorems.hex_56.hex_5c.Thm_GlobalTheory_TrueGeo_BddFin_exists_bound
import Theorems.hex_2a.hex_ae.Thm_GlobalTheory_TrueGeo_BddFin_nrmFin_pow
import Theorems.hex_91.hex_c9.Thm_GlobalTheory_TrueGeo_ProjTest_isEqn_eqn
import Theorems.hex_80.hex_49.Thm_GlobalTheory_TrueGeo_Res_regAt_pow
import Theorems.hex_d9.hex_96.Thm_GlobalTheory_TrueGeo_SmallSec_exists_lift
import Theorems.hex_48.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_surjective
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_e7.hex_6b.Thm_GlobalTheory_TrueGeo_SmallSec_mem_range_j
import Theorems.hex_5d.hex_5a.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_fnMap_iff
import Theorems.hex_42.hex_17.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_iff
import Theorems.hex_87.hex_4d.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_pow
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnMap
import Theorems.hex_26.hex_83.Thm_GlobalTheory_TrueGeo_isEqn_eqn
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_81.hex_8e.Thm_GlobalTheory_TwoLattices_exists_lift
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_79.hex_61.Thm_GlobalTheory_UU_BiLift_exists_lift
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_UU_TQ_exists_lift
import Theorems.hex_cd.hex_20.Thm_GlobalTheory_UU_TowerEx_exists_lift
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_Unif_PolyStep_exists_lift
import Theorems.hex_4e.hex_91.Thm_GlobalTheory_UnitTheta_exists_bound
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_ZH_ClosLift_exists_lift
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_ZH_ClosureLifting_exists_lift
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ZH_SecCoord_exists_lift
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_86.hex_80.Thm_GlobalTheory_ZH_TorsionValue_exists_lift
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_74.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_exists_lift
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_7a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_zero
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
import Theorems.hex_74.hex_ce.Thm_ReciprocityTheory_PGsh_BX_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.BdFin
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.TrueGeo.SmallSec
  GlobalTheory.TrueGeo.BddFin GlobalTheory.LineNorm
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CovHt.Link.BdFin
theorem _root_.solution {C : CxSt F} {Y : Var F} {A : Adl C Y} (hA : FromModel Y A.D (eqn A.D) A.lg) {τ : ℕ}
    {f : Y.Fn} (hf : f ∈ A.secs τ) :
    ∃ (a : 𝓞 F) (k : ℕ+), a ≠ 0 ∧ ∀ v e y,
      NumberField.HeightOneSpectrum.adicAbv F v a * A.nrmFin v τ f e y ^ (A.n * k : ℕ) ≤ 1 := by
  obtain ⟨M, L, k, r, hL, hr, hfin⟩ := hA
  have := M.ar.isIntegral
  have := isPreimmersion_j M
  have : QuasiCompact M.p := by
    obtain ⟨N, c, hc, h⟩ := M.ar.isProjOver
    have := isProper_str (𝓞 F) N
    rw [← h]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace M.p
  have hη := j_gen_specializes M
  choose t ht using fun i : L.ι => fnMap_surjective M.j hη ((f ^ (A.n : ℕ)) ^ (k : ℕ) * (r fun _ => i) ^ τ)
  have hmem {x : Y.X} {i : L.ι} (h : M.j x ∈ L.U i) :
      x ∈ (L.pull M.j).U fun _ => i := Set.mem_iInter.2 fun _ => h
  have hreg (x : Y.X) (i : L.ι) (h : M.j x ∈ L.U i) : RegAt (M.j x) (t i) := by
    have hu : A.D.IsEqn _ (eqn A.D x) := Base.isEqn_eqn _ _
    have hb := ((hu.nsmul τ).regularAt_iff).1 (Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 hf _)
    rw [Units.val_pow_eq_pow_val] at hb
    rw [← regAt_fnMap_iff M.j hη, ht, ← regAt_iff hu (hr.isEqn _ x (hmem h)), pow_mul, ← mul_pow]
    exact regAt_pow hb _
  obtain ⟨a, ha, hb⟩ := exists_bound M.p L.U (exists_chart hL) t fun i z hz h => by
    obtain ⟨z, rfl⟩ := mem_range_j M h
    exact hreg z i hz
  refine ⟨a, k, ha, fun v e y => ?_⟩
  obtain ⟨yt, h⟩ := exists_lift M e y
  obtain ⟨i, hi, h₁⟩ := hb v e yt (by rw [h, Category.assoc, M.pb.w, ← Category.assoc, y.2])
  have h₂ : M.j (below y.1) ∈ L.U i := by
    change below (y.1 ≫ M.j) ∈ _
    rw [← h]
    exact hi (x := spMap e.O.subtype (IsLocalRing.closedPoint _)) trivial
  rw [h] at h₁
  have hl := hfin v e y yt (fun _ => i) h hi
  rw [nrmFin_pow A hf e y (hr.isEqn _ _ (hmem h₂)) (c := 0) (by rw [hl, sub_zero]), ← ht,
    valAt_fnMap _ _ _ (hreg _ i h₂), mul_zero, neg_zero, Real.exp_zero, mul_one]
  exact h₁ (hreg _ i h₂)
end GlobalTheory.CovHt.Link.BdFin

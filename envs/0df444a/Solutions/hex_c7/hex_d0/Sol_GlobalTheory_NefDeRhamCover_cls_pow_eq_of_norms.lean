-- Prove2me | solution 1 for GlobalTheory.NefDeRhamCover.cls_pow_eq_of_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:27:02.909621+00:00
-- url     : https://prove2.me/submissions/32e7ce74-b2d2-480f-be06-a1227dfc83e9

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullback
import Definitions.hex_17.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedModelDominantCurveRestriction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleSectionsAvoidClosedPoints
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCover
import Definitions.hex_29.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DominantInducedModelReduction
import Theorems.hex_ee.hex_61.Thm_CrisToDeRhamInjective_Bridge_alg_Bcris_injective_aux_algebraMap_injective
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_66.hex_9d.Thm_Formalism_DV_GaussP_algebraMap_injective
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_95.hex_36.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_pow
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_03.hex_c9.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_23.hex_d1.Thm_Formalism_L2_G_Quad_algebraMap_injective
import Theorems.hex_d7.hex_82.Thm_Formalism_MainNotions_BridgeLemma_LocGen_pow
import Theorems.hex_79.hex_b9.Thm_Formalism_MainNotions_DIV_Ev_ge
import Theorems.hex_f1.hex_9f.Thm_Formalism_MainNotions_LemmaBAlt_HomD_pow
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_10.hex_b6.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_pow
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_95.hex_33.Thm_GlobalTheory_AnValGenCorr_exists_chart
import Theorems.hex_8f.hex_c0.Thm_GlobalTheory_AnValGenRd_exists_chart
import Theorems.hex_17.hex_19.Thm_GlobalTheory_ArInt_Model_IsConst_pow
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_0f.hex_61.Thm_GlobalTheory_CoverNorm_norms_pow
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_b8.hex_e5.Thm_GlobalTheory_DetHT_TestPt_exists_chart
import Theorems.hex_da.hex_0a.Thm_GlobalTheory_DetHT_TestPt_exists_integral_point
import Theorems.hex_bd.hex_ff.Thm_GlobalTheory_Dict_Lift_exists_chart
import Theorems.hex_53.hex_c7.Thm_GlobalTheory_EX_TameTied_pow
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_b2.hex_20.Thm_GlobalTheory_ExtValueGroup_log_w_rat
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
import Theorems.hex_9f.hex_b9.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_pos
import Theorems.hex_cf.hex_51.Thm_GlobalTheory_FlatRow_IsSqNorm_pos
import Theorems.hex_0e.hex_bd.Thm_GlobalTheory_FockCompare_RealChart_exists_chart
import Theorems.hex_5c.hex_21.Thm_GlobalTheory_FockCompare_exists_chart
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_d9.hex_6b.Thm_GlobalTheory_GtDescent_exists_integral_point
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_HasLogGrowth_pow
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_c2.hex_4a.Thm_GlobalTheory_HermLB_Isometric_pow
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_f1.hex_12.Thm_GlobalTheory_HtGen_FlagPoint_chart
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_fe.hex_80.Thm_GlobalTheory_IsLogBoundedScalar_pow
import Theorems.hex_ff.hex_5a.Thm_GlobalTheory_KeyFam_Val_pow
import Theorems.hex_db.hex_a1.Thm_GlobalTheory_KeyKa_KaHol_exists_chart
import Theorems.hex_62.hex_0b.Thm_GlobalTheory_KeyRoot_IsVal_pow
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_2c.hex_8b.Thm_GlobalTheory_LineNorm_Add_GivenBy_pow
import Theorems.hex_5e.hex_05.Thm_GlobalTheory_LineNorm_Glue_IsChart_pow
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_LineNorm_Good_congr
import Theorems.hex_c8.hex_cd.Thm_GlobalTheory_LocM_BaseMdl_exists_chart
import Theorems.hex_49.hex_34.Thm_GlobalTheory_LocM_Bdy_IsReading_cls
import Theorems.hex_6c.hex_8d.Thm_GlobalTheory_LocM_Bdy_IsReading_pos
import Theorems.hex_23.hex_15.Thm_GlobalTheory_LocM_FJ_exists_chart
import Theorems.hex_43.hex_05.Thm_GlobalTheory_LocM_Mdl_exists_chart
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_LocM_Per_Rel_congr
import Theorems.hex_97.hex_58.Thm_GlobalTheory_LocM_StepFrame_Bas_congr
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_af.hex_cb.Thm_GlobalTheory_LogDR_exists_chart
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
import Theorems.hex_2e.hex_09.Thm_GlobalTheory_ModelCharts_exists_chart
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_4b.hex_2e.Thm_GlobalTheory_NefHodgeTateAt_cls_eq_of_norms
import Theorems.hex_dc.hex_18.Thm_GlobalTheory_NefHodgeTateAt_exists_integral_point
import Theorems.hex_80.hex_ed.Thm_GlobalTheory_NefHodgeTateAt_norms_scale
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_a1.hex_4c.Thm_GlobalTheory_ShFam_EigLoc_exists_chart
import Theorems.hex_3b.hex_ab.Thm_GlobalTheory_ShFam_Hor_Mark_HolAt_congr
import Theorems.hex_47.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_exists_chart
import Theorems.hex_9c.hex_39.Thm_GlobalTheory_SimilUnit_IsVal_pow
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_b2.hex_ad.Thm_GlobalTheory_ThetaReal_algebraMap_injective
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_ee.hex_66.Thm_GlobalTheory_TrivFlag_NormsAt_congr
import Theorems.hex_27.hex_33.Thm_GlobalTheory_TrueGeo_ArUniq_Reads_pow
import Theorems.hex_4b.hex_f7.Thm_GlobalTheory_TrueGeo_ValGroup_exists_log_sub
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_4d.hex_1e.Thm_GlobalTheory_Weight_StrictPos_pow
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_b7.hex_ae.Thm_GlobalTheory_exists_mul_eq_log_adicAbv_sub
import Theorems.hex_bb.hex_2c.Thm_GlobalTheory_isoTransvection_pow
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_e2.hex_f7.Thm_PIW_AdelClassFin_DictRing_algebraMap_injective
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_02.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Mult_pow
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_8b.hex_31.Thm_Reformulated_AutPerF_Bst_algebraMap_injective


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.TrueGeo
open scoped ENNReal Classical
open Limits
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.NefHodgeTateAt
open GlobalTheory GlobalTheory.NefDeRhamCover
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.NefDeRhamCover
theorem _root_.solution {V : Cover Y} {L L' : HermLB V.p} {f : Y.X → Y.Fn} {a a' : ∀ σ : F →+* ℂ, Pts Y σ → ℝ}
    {l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ} {c : HeightOneSpectrum (𝓞 F) → ℝ}
    (hc : (Function.support c).Finite) (h : Norms V L f a fun v e y => l v e y + c v) (h' : Norms V L' f a' l) :
    ∃ m : ℕ, 0 < m ∧ cls (L.pow m).B (L.pow m).isLB = cls (L'.pow m).B (L'.pow m).isLB := by
  obtain ⟨m, b, b', hb, hb', E⟩ := GlobalTheory.exists_mul_eq_log_adicAbv_sub F c hc fun v => by
    obtain ⟨e⟩ : Nonempty (Ext v) := inferInstance
    obtain ⟨y, z, yt, e₁, e₂⟩ := exists_integral_point V v e
    obtain ⟨r, -, -, -, hf⟩ := h
    obtain ⟨r', -, -, -, hf'⟩ := h'
    have chart (B : HermLB V.p) : ∃ i, ⊤ ≤ yt ⁻¹ᵁ B.B.U i := by
      obtain ⟨i, hi⟩ := exists_chart B.isLB (yt (IsLocalRing.closedPoint e.O))
      exact ⟨i, ((IsLocalRing.closedPoint_mem_iff (R := e.O) (yt ⁻¹ᵁ B.B.U i)).1 hi).ge⟩
    obtain ⟨i, hi⟩ := chart L
    obtain ⟨i', hi'⟩ := chart L'
    have h₁ := hf v e y z yt (fun _ => i) e₁ e₂ hi
    have h₂ := hf' v e y z yt (fun _ => i') e₁ e₂ hi'
    obtain ⟨α, hα, h₃⟩ := ValGroup.exists_log_sub e.w
      (valAt z (V.φ (f (below y.1)) * (r' fun _ => i' : V.G.functionFieldˣ)))
      (valAt z (V.φ (f (below y.1)) * (r fun _ => i : V.G.functionFieldˣ)))
    have : c v = Real.log (e.w α) := by
      rw [← h₃, ← h₁, ← h₂]
      ring
    rw [this]
    exact GlobalTheory.ExtValueGroup.log_w_rat F v e α hα
  have ne {x : 𝓞 F} (hx : x ≠ 0) : algebraMap (𝓞 F) F x ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hx
  obtain ⟨a₁, h₁⟩ := norms_scale (norms_pow F Y V L _ _ _ m h) (ne hb')
  obtain ⟨a₂, h₂⟩ := norms_scale (norms_pow F Y V L' _ _ _ m h') (ne hb)
  exact ⟨m, m.pos, cls_eq_of_norms h₁ (h₂.congr (fun _ => rfl) (fun _ _ => rfl) fun v e y => by
    linear_combination -E v)⟩
end GlobalTheory.NefDeRhamCover

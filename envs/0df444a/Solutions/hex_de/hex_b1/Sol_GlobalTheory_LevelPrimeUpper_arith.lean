-- Prove2me | solution 1 for GlobalTheory.LevelPrimeUpper.arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:04:36.106836+00:00
-- url     : https://prove2.me/submissions/a3afa580-8cca-4f3b-972e-3b5c47a21b2a

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembers
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EventuallyConstructedPointHostSizeNumerical
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BinaryHermitianFormRepresentsTotallyPositive
import Definitions.hex_2f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermondeStatement
import Definitions.hex_e9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CloudAddNodeLeTenBaseSizeStatement
import Definitions.hex_d5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceUpperBoundAllMembers
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_7d.hex_0b.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_t1
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_3b.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_t1
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_bb.hex_5b.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_key
import Theorems.hex_3c.hex_7b.Thm_Formalism_L2_SG_Pf_Tau_t2
import Theorems.hex_b4.hex_84.Thm_Formalism_L2_SG_Pf_Tau_t4
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_0b.hex_9f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b4
import Theorems.hex_70.hex_75.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b5
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_11.hex_00.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugacyRepresentativeSystems_SameCls_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_9b.hex_d7.Thm_MassDataMassesW_NLev_key
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_83.hex_84.Thm_PI_OmFibreUniq_W_SdCore_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2c.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5a.hex_59.Thm_ReciprocityTheory_PGsh_b4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelPrimeUpper
open Formalism.MainNotions.StandardLattice Finset
namespace GlobalTheory.LevelPrimeUpper
theorem _root_.solution (f k m LL lv l2v SL lg S5 S6 X : ℝ) (hf : 1 ≤ f) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hmk : 100 * m ^ 2 ≤ k) (hL : 1 ≤ LL) (hlv : lv ≤ LL) (hl2v : 0 ≤ l2v) (hSL : SL ≤ f * m)
    (hlg : lg ≤ 18 * LL) (hS5 : S5 ≤ 0) (hS6 : S6 ≤ f * ((k * m + m ^ 2) * (LL + 3)))
    (hX : f * k * X = f * ((m - 1) * k + m * (m - 1) / 2) * lv - f * ((m - 1) / 2) * l2v + SL +
      f * (m * (2 * k + m - 1) / 2) * lg + f * S5 + S6) :
    X + 1 / (f * k) ≤ 25 * m * LL := by
  have hf0 : 0 < f := by linarith
  have hk0 : 0 < k := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hkm0 : 0 ≤ k * m + m ^ 2 := by positivity
  have hA1 : 0 ≤ (m - 1) * k + m * (m - 1) / 2 := by
    have : 0 ≤ (m - 1) * k := mul_nonneg (by linarith) hk0.le
    have : 0 ≤ m * (m - 1) := mul_nonneg hm0 (by linarith)
    linarith
  have hA1' : (m - 1) * k + m * (m - 1) / 2 ≤ k * m + m ^ 2 := by
    have : (m - 1) * k + m * (m - 1) / 2 = k * m + m ^ 2 - (k + m ^ 2 / 2 + m / 2) := by ring
    have : 0 ≤ k + m ^ 2 / 2 + m / 2 := by positivity
    linarith
  have hA4 : 0 ≤ m * (2 * k + m - 1) / 2 := by
    have : 0 ≤ m * (2 * k + m - 1) := mul_nonneg hm0 (by linarith)
    linarith
  have hA4' : m * (2 * k + m - 1) / 2 ≤ k * m + m ^ 2 := by
    have : m * (2 * k + m - 1) / 2 = k * m + m ^ 2 - (m ^ 2 / 2 + m / 2) := by ring
    have : 0 ≤ m ^ 2 / 2 + m / 2 := by positivity
    linarith
  have t1 : ((m - 1) * k + m * (m - 1) / 2) * lv ≤ (k * m + m ^ 2) * LL :=
    (mul_le_mul_of_nonneg_left hlv hA1).trans (mul_le_mul_of_nonneg_right hA1' (by linarith))
  have t2 : 0 ≤ ((m - 1) / 2) * l2v := mul_nonneg (by linarith) hl2v
  have t4 : m * (2 * k + m - 1) / 2 * lg ≤ (k * m + m ^ 2) * (18 * LL) := by
    rcases le_or_gt 0 lg with h0 | h0
    · exact (mul_le_mul_of_nonneg_left hlg hA4).trans (mul_le_mul_of_nonneg_right hA4' (by linarith))
    · have : m * (2 * k + m - 1) / 2 * lg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA4 h0.le
      have : 0 ≤ (k * m + m ^ 2) * (18 * LL) := by positivity
      linarith
  have key : k * X ≤ (k * m + m ^ 2) * (20 * LL + 3) + m := by
    have e : f * (k * X) = f * ((m - 1) * k + m * (m - 1) / 2) * lv - f * ((m - 1) / 2) * l2v + SL +
        f * (m * (2 * k + m - 1) / 2) * lg + f * S5 + S6 := by rw [← hX]; ring
    have b1 : f * ((m - 1) * k + m * (m - 1) / 2) * lv ≤ f * ((k * m + m ^ 2) * LL) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left t1 hf0.le
    have b2 : 0 ≤ f * ((m - 1) / 2) * l2v := by rw [mul_assoc]; exact mul_nonneg hf0.le t2
    have b4 : f * (m * (2 * k + m - 1) / 2) * lg ≤ f * ((k * m + m ^ 2) * (18 * LL)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left t4 hf0.le
    have b5 : f * S5 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hf0.le hS5
    have e2 : f * ((k * m + m ^ 2) * (20 * LL + 3) + m) = f * ((k * m + m ^ 2) * LL) + f * m +
        f * ((k * m + m ^ 2) * (18 * LL)) + f * ((k * m + m ^ 2) * (LL + 3)) := by ring
    have hsum : f * (k * X) ≤ f * ((k * m + m ^ 2) * (20 * LL + 3) + m) := by
      rw [e, e2]; linarith
    exact le_of_mul_le_mul_left hsum hf0
  have hm2 : m ^ 2 ≤ 0.01 * (k * m) := by
    have h1 : m ^ 2 ≤ 0.01 * k := by linarith
    have h2 : 0.01 * k ≤ 0.01 * (k * m) := by
      have : k ≤ k * m := le_mul_of_one_le_right hk0.le (by linarith)
      linarith
    linarith
  have hmk' : m ≤ k := by nlinarith
  have h20 : 0 ≤ 20 * LL + 3 := by linarith
  have key2 : k * X ≤ k * (1.01 * m * (20 * LL + 3) + 1) := by
    have h1 : (k * m + m ^ 2) * (20 * LL + 3) ≤ (1.01 * (k * m)) * (20 * LL + 3) :=
      mul_le_mul_of_nonneg_right (by linarith) h20
    have e3 : k * (1.01 * m * (20 * LL + 3) + 1) = (1.01 * (k * m)) * (20 * LL + 3) + k := by ring
    rw [e3]; linarith
  have hXle : X ≤ 1.01 * m * (20 * LL + 3) + 1 := le_of_mul_le_mul_left key2 hk0
  have hfk : 1 / (f * k) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 1 * 1 ≤ f * k := mul_le_mul hf hk zero_le_one hf0.le
    linarith
  have hmL : m ≤ m * LL := le_mul_of_one_le_right hm0 hL
  have e4 : 1.01 * m * (20 * LL + 3) + 1 = 20.2 * (m * LL) + 3.03 * m + 1 := by ring
  rw [e4] at hXle
  have e5 : 25 * m * LL = 25 * (m * LL) := by ring
  rw [e5]
  linarith
end GlobalTheory.LevelPrimeUpper

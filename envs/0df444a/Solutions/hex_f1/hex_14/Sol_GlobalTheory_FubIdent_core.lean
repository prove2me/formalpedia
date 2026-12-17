-- Prove2me | solution 1 for GlobalTheory.FubIdent.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:35:31.766812+00:00
-- url     : https://prove2.me/submissions/65db4b42-8405-4156-8066-e53fe6b1d2fb

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOffClosedSubsetStatement
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFibreOverCellStatement
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralDensityChartStatement
import Definitions.hex_b0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPositiveNegativePartsStatement
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralDensityFormula
import Theorems.hex_74.hex_8d.Thm_GlobalTheory_FubIdent_ofReal_abs_eq_add
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_8a.hex_34.Thm_Formalism_L2_Pj_Crude_OrdGe_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_c0.hex_f2.Thm_GlobalTheory_CurveDens_IsDens_add
import Theorems.hex_87.hex_98.Thm_GlobalTheory_CurveDens_IsDens_mul
import Theorems.hex_29.hex_3f.Thm_GlobalTheory_CurveDens_IsDens_neg
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_FrameNormLie_Supp_mul
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_c0.hex_14.Thm_GlobalTheory_HTLat_OmegaRank_Corr_mul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_49.hex_60.Thm_GlobalTheory_HodgeTateStep_HasDlog_mul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_LogDR_IsNabla_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_b7.hex_9a.Thm_GlobalTheory_MixDens_IsDens_add
import Theorems.hex_cf.hex_79.Thm_GlobalTheory_MixDens_IsDens_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_dd.hex_de.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_add
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_d3.hex_06.Thm_GlobalTheory_ShFam_Pad_CoordAt_const_mul
import Theorems.hex_b5.hex_3e.Thm_GlobalTheory_ShFam_Pad_IsBetti_const_mul
import Theorems.hex_23.hex_e0.Thm_GlobalTheory_ShFam_Pad_IsCoord_const_mul
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_95.hex_ed.Thm_GlobalTheory_T_lintegral_positive_negative_parts
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_TripleGlue_DensePart_restrict
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_b9.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eR
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul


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
open GlobalTheory GlobalTheory.FubIdent
namespace GlobalTheory.FubIdent
theorem _root_.solution {β α : Type} [MeasurableSpace β] [MeasurableSpace α] (μ : Measure β) (ν : Measure α)
    (K : Set β) (hK : MeasurableSet K) (a G : β → ℝ) (φ : β → α → ℝ)
    (hφ : ∀ u ∈ K, AEMeasurable (φ u) ν) (hint : ∀ u ∈ K, ∫ x, φ u x ∂ν = G u)
    (ha : AEMeasurable a (μ.restrict K)) (hG : AEMeasurable G (μ.restrict K))
    (hpp : AEMeasurable (fun u => ∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (φ u x) ∂ν) (μ.restrict K))
    (hmp : AEMeasurable (fun u => ∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (φ u x) ∂ν) (μ.restrict K))
    (hapos : AEMeasurable (fun u => ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (φ u x) ∂ν) (μ.restrict K))
    (haneg : AEMeasurable (fun u => ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (-φ u x) ∂ν) (μ.restrict K))
    (hfp : (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (φ u x) ∂ν ∂μ) ≠ ⊤)
    (hfn : (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (-φ u x) ∂ν ∂μ) ≠ ⊤) :
    ((∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (φ u x) ∂ν ∂μ) +
        (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (-φ u x) ∂ν ∂μ) +
        ((∫⁻ u in K, ENNReal.ofReal (a u) * ENNReal.ofReal (-G u) ∂μ) +
          ∫⁻ u in K, ENNReal.ofReal (-a u) * ENNReal.ofReal (G u) ∂μ) =
      (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (-φ u x) ∂ν ∂μ) +
        (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (φ u x) ∂ν ∂μ) +
        ((∫⁻ u in K, ENNReal.ofReal (a u) * ENNReal.ofReal (G u) ∂μ) +
          ∫⁻ u in K, ENNReal.ofReal (-a u) * ENNReal.ofReal (-G u) ∂μ)) ∧
    (∫⁻ u in K, ENNReal.ofReal |a u| * ENNReal.ofReal (G u) ∂μ) +
        (∫⁻ u in K, ENNReal.ofReal |a u| * ENNReal.ofReal (-G u) ∂μ) ≤
      (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (φ u x) ∂ν ∂μ) +
        ∫⁻ u in K, ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (-φ u x) ∂ν ∂μ := by
  have habs : ∀ u ∈ K, (∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal |φ u x| ∂ν) =
      (∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (φ u x) ∂ν) +
        ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (-φ u x) ∂ν := by
    intro u hu
    rw [← lintegral_add_left' (((hφ u hu).ennreal_ofReal).const_mul _)]
    refine lintegral_congr fun x => ?_
    rw [ofReal_abs_eq_add (φ u x), mul_add]
  have hsum : (∫⁻ u in K, (∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (φ u x) ∂ν) +
      ∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal (-φ u x) ∂ν ∂μ) ≠ ⊤ := by
    rw [lintegral_add_left' hapos]
    exact ENNReal.add_ne_top.2 ⟨hfp, hfn⟩
  have hfin : ∀ᵐ u ∂μ, u ∈ K →
      (∫⁻ x, ENNReal.ofReal |a u| * ENNReal.ofReal |φ u x| ∂ν) ≠ ⊤ := by
    have h1 := ae_lt_top' (hapos.add haneg) hsum
    rw [ae_restrict_iff' hK] at h1
    filter_upwards [h1] with u hu huK
    rw [habs u huK]
    exact (hu huK).ne
  have hA : AEMeasurable (fun u => |a u|) (μ.restrict K) := continuous_abs.measurable.comp_aemeasurable ha
  have hc1 : AEMeasurable (fun u => ENNReal.ofReal (a u) * ENNReal.ofReal (-G u)) (μ.restrict K) :=
    ha.ennreal_ofReal.mul hG.neg.ennreal_ofReal
  have hc2 : AEMeasurable (fun u => ENNReal.ofReal (-a u) * ENNReal.ofReal (G u)) (μ.restrict K) :=
    ha.neg.ennreal_ofReal.mul hG.ennreal_ofReal
  have hc3 : AEMeasurable (fun u => ENNReal.ofReal (a u) * ENNReal.ofReal (G u)) (μ.restrict K) :=
    ha.ennreal_ofReal.mul hG.ennreal_ofReal
  have hc4 : AEMeasurable (fun u => ENNReal.ofReal (-a u) * ENNReal.ofReal (-G u)) (μ.restrict K) :=
    ha.neg.ennreal_ofReal.mul hG.neg.ennreal_ofReal
  have hc5 : AEMeasurable (fun u => ENNReal.ofReal |a u| * ENNReal.ofReal (G u)) (μ.restrict K) :=
    hA.ennreal_ofReal.mul hG.ennreal_ofReal
  refine ⟨?_, ?_⟩
  · have eL : ((∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (φ u x) ∂ν ∂μ) +
        (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (-φ u x) ∂ν ∂μ) +
        ((∫⁻ u in K, ENNReal.ofReal (a u) * ENNReal.ofReal (-G u) ∂μ) +
          ∫⁻ u in K, ENNReal.ofReal (-a u) * ENNReal.ofReal (G u) ∂μ)) =
        ∫⁻ u in K, ((∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (φ u x) ∂ν) +
          (∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (-φ u x) ∂ν)) +
          (ENNReal.ofReal (a u) * ENNReal.ofReal (-G u) + ENNReal.ofReal (-a u) * ENNReal.ofReal (G u)) ∂μ := by
      have h12 : AEMeasurable (fun u => ENNReal.ofReal (a u) * ENNReal.ofReal (-G u) +
          ENNReal.ofReal (-a u) * ENNReal.ofReal (G u)) (μ.restrict K) := hc1.add hc2
      rw [lintegral_add_right' _ h12, lintegral_add_left' hpp, lintegral_add_left' hc1]
    have eR : ((∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (-φ u x) ∂ν ∂μ) +
        (∫⁻ u in K, ∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (φ u x) ∂ν ∂μ) +
        ((∫⁻ u in K, ENNReal.ofReal (a u) * ENNReal.ofReal (G u) ∂μ) +
          ∫⁻ u in K, ENNReal.ofReal (-a u) * ENNReal.ofReal (-G u) ∂μ)) =
        ∫⁻ u in K, ((∫⁻ x, ENNReal.ofReal (a u) * ENNReal.ofReal (-φ u x) ∂ν) +
          (∫⁻ x, ENNReal.ofReal (-a u) * ENNReal.ofReal (φ u x) ∂ν)) +
          (ENNReal.ofReal (a u) * ENNReal.ofReal (G u) + ENNReal.ofReal (-a u) * ENNReal.ofReal (-G u)) ∂μ := by
      have h34 : AEMeasurable (fun u => ENNReal.ofReal (a u) * ENNReal.ofReal (G u) +
          ENNReal.ofReal (-a u) * ENNReal.ofReal (-G u)) (μ.restrict K) := hc3.add hc4
      rw [lintegral_add_right' _ h34, lintegral_add_right' _ hmp, lintegral_add_left' hc3]
    rw [eL, eR]
    refine setLIntegral_congr_fun_ae hK ?_
    filter_upwards [hfin] with u hfu huK
    have F := GlobalTheory.T.lintegral_positive_negative_parts α ν (a u) (G u) (φ u) (hφ u huK) (hint u huK)
    have m1 : AEMeasurable (fun x => ENNReal.ofReal (a u) * ENNReal.ofReal (φ u x)) ν :=
      ((hφ u huK).ennreal_ofReal).const_mul _
    have m2 : AEMeasurable (fun x => ENNReal.ofReal (a u) * ENNReal.ofReal (-φ u x)) ν :=
      ((hφ u huK).neg.ennreal_ofReal).const_mul _
    rw [← lintegral_add_left' m1, ← lintegral_add_left' m2]
    exact F.2 (hfu huK)
  · have eA : (∫⁻ u in K, ENNReal.ofReal |a u| * ENNReal.ofReal (G u) ∂μ) +
        (∫⁻ u in K, ENNReal.ofReal |a u| * ENNReal.ofReal (-G u) ∂μ) =
        ∫⁻ u in K, ENNReal.ofReal |a u| * ENNReal.ofReal |G u| ∂μ := by
      rw [← lintegral_add_left' hc5]
      refine lintegral_congr fun u => ?_
      rw [ofReal_abs_eq_add (G u), mul_add]
    rw [eA, ← lintegral_add_left' hapos]
    refine setLIntegral_mono_ae (hapos.add haneg) ?_
    filter_upwards with u huK
    rw [← habs u huK]
    exact (GlobalTheory.T.lintegral_positive_negative_parts α ν (a u) (G u) (φ u) (hφ u huK) (hint u huK)).1
end GlobalTheory.FubIdent

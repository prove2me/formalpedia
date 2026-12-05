-- Prove2me | solution 1 for GlobalTheory.RunPrimeData.small_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:52:47.042932+00:00
-- url     : https://prove2.me/submissions/43dd8e96-65ee-4d8d-8051-92110df8bc7f

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_70.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BirationalOfFormRatiosFullTrdeg
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PageHypothesesAtCuspStatement
import Definitions.hex_96.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IInfLeOfCombBound
import Definitions.hex_2d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonSectionsOfNoLeadingTerm
import Definitions.hex_30.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LowerBoundConstAtLargeMultipleNumericalBounds
import Definitions.hex_8e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PhiFDEqZeroAtLastIndex
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRunParametersAtTypePrimesProduct
import Definitions.hex_8a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AuxiliaryCuspFormConstantMonotone
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_a9.hex_fb.Thm_Formalism_MainNotions_WeightFamilies_one_le_zBase
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open GlobalTheory GlobalTheory.RunPrimeData
namespace GlobalTheory.RunPrimeData
theorem _root_.solution {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {large₂ : SizeData₂ D} {H : KHyp}
    {C2 A2 CT : ℝ} {ka wL wF : WeightFamilies.Wt D j} {Tn nP nW : ℕ} {h0 : ℝ}
    (hP : PageOK large₂ X H C2 A2 CT ka wL wF Tn nP nW h0) :
    0 ≤ large₂.sc.L ∧ 0 ≤ Zb D large₂ ∧ 0 ≤ cc D large₂ C2 A2 7 wL ∧ OPO large₂ B ∧ 1 ≤ WeightFamilies.PPv D large₂ 200000 2 ∧
      1 ≤ 200000 * zBase large₂ ^ 2 := by
  have hZ1 : 1 ≤ zBase large₂ := WeightFamilies.one_le_zBase large₂
  obtain ⟨hA, hS, -, -, -⟩ := hP.hyp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hO, hd⟩ := hS
  have hC : 0 ≤ C2 := by have := hd.1; rw [hP.tie.1] at this; linarith
  have hrd : 0 ≤ D.host.rdE := le_trans (by positivity) hP.frd
  have hL : 0 ≤ large₂.sc.L := by
    by_contra hn
    have h1 : (0 : ℝ) ≤ (D.R.f : ℝ) * (D.R.r : ℝ) := by positivity
    have h2 := mul_nonpos_of_nonneg_of_nonpos h1 (not_le.1 hn).le
    unfold zBase at hZ1
    linarith
  refine ⟨hL, le_trans zero_le_one hZ1, ?_, hO, ?_, by nlinarith⟩
  · unfold cc WeightFamilies.RRv WeightFamilies.PPv
    have := Real.rpow_nonneg hrd 7
    have := Real.rpow_nonneg (le_trans zero_le_one hZ1) A2
    positivity
  · unfold WeightFamilies.PPv
    have := Real.one_le_rpow hZ1 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
end GlobalTheory.RunPrimeData

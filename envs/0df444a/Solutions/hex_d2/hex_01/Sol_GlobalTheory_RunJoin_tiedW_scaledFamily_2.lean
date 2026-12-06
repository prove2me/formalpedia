-- Prove2me | solution 2 for GlobalTheory.RunJoin.tiedW_scaledFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:52.249998+00:00
-- url     : https://prove2.me/submissions/c6c4d181-716d-41db-8073-b5eddbac7aff

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_55.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PageTwoLeLAndSigns
import Definitions.hex_5c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PageRowsOfLe
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightsBelow
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeExpOfLogLe
import Definitions.hex_ea.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogLeOfLePowMulPow
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLatticeWeightScalarNeZeroAndLogBounds
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ScaledFamily
import Definitions.hex_42.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupBoundsLeGeneratorConstantMulSize
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogTwoMulCountLeMulSize
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GamAtOfLawsCore
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SizePageRowsOfSizePageAt
import Definitions.hex_5a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LowerBoundAtFramesFamilyWithScaledThetaRulesStatement
import Definitions.hex_1d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortThetaFamilyWithBlockPolynomialRulesStatement
import Definitions.hex_47.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ScaledThetaLatticeGeneratorsNoCommonZeroStatement
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeightStatement
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicGermValueChartIndependentStatement
import Definitions.hex_ae.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGenerators
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c5.hex_eb.Thm_GlobalTheory_LogSupMultiple_log_supN_bounds
import Theorems.hex_bf.hex_cd.Thm_GlobalTheory_ScaledGenerators_span_scaled
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open GlobalTheory.RunIn GlobalTheory.BlockTh
open GlobalTheory GlobalTheory.RunJoin
namespace GlobalTheory.RunJoin
theorem _root_.solution {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (ka wL wF : WeightFamilies.Wt D j)
    (S : Scal B) {N : ℕ} (w0 : Fin N → B.Cusp j wL) (a b G Prw : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ σ : B.KO →+* ℂ, Real.log ‖σ (S.sW : B.KO)‖ ≤ a)
    (hspan : Submodule.span (𝓞 B.KO) (Set.range w0) = X.thAll wL)
    (hw : ∀ k σ, Real.log (B.supN j wL σ (w0 k)) ≤ b) (hG : a + b ≤ G * wL.size)
    (hM : X.WWc S.sW wL ≤ B.Mlat j wL) (hN : Real.log N ≤ Prw * (wL.size - 1)) :
    (scaledFamily X ka wL wF S w0 (a + b)).TiedW S G Prw := by
  obtain ⟨hsm, -, hmean⟩ := GlobalTheory.LogSupMultiple.log_supN_bounds D B j wL
  have hspan' := GlobalTheory.ScaledGenerators.span_scaled X wL S.sW w0 hspan
  refine ⟨hspan', ?_, hN, ?_, ?_⟩
  · intro k
    apply hM
    rw [← hspan']
    exact Submodule.subset_span ⟨k, rfl⟩
  · intro σ k
    exact hsm σ (S.sW : B.KO) (w0 k) a b (by linarith) (hs σ) (hw k σ) hb ha
  · show (∑ _σ : B.KO →+* ℂ, (a + b)) / (Fintype.card (B.KO →+* ℂ) : ℝ) ≤ G * wL.size
    rw [hmean]
    exact hG
end GlobalTheory.RunJoin

-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.setIntegral_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:11:10.145425+00:00
-- url     : https://prove2.me/submissions/46b825d3-21ea-479f-a719-c56aa1367498

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution (μ : Measure G) [μ.IsMulRightInvariant] {S : Set G} (hS : MeasurableSet S) (w : G)
    (hw : ∀ g, g * w ∈ S ↔ g ∈ S) (F : G → ℂ) : ∫ g in S, F (g * w) ∂μ = ∫ g in S, F g ∂μ := by
  rw [← integral_indicator hS, ← integral_indicator hS, ← integral_mul_right_eq_self (S.indicator F) w]
  congr 1
  funext g
  by_cases h : g ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hw g).2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hw g).1 h'))]
end PositivityTheory.ThK.SplitLoc

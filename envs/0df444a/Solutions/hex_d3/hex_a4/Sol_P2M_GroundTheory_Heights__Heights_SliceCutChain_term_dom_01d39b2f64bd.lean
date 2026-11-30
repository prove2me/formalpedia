-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutChain_term_dom_01d39b2f64bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:00.736708+00:00
-- url     : https://prove2.me/submissions/e8ec73d5-2dba-469c-aab0-8d4c2062362a

import Mathlib
import Definitions.hex_a1.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_ab.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHessCCompPluri
import Definitions.hex_07.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLogLogCutHessDeriv
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_59.hex_aa.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsPiola
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutChain
namespace GroundTheory.Heights₂.Heights.SliceCutChain
theorem _root_.solution {X : Type*} (B : Set X) (band : X → Prop) (p q r : X → ℝ) (M m : ℝ) (x : X)
    (h0 : ¬ band x → r x = 0) (hB : band x → x ∈ B) (hr : band x → |r x| ≤ M) (hM : 0 ≤ M) :
    |(p x - q x) * r x * m| ≤ |p x * r x * m| + M * |B.indicator q x * m| := by
  by_cases hb : band x
  · rw [Set.indicator_of_mem (hB hb)]
    have e : (p x - q x) * r x * m = p x * r x * m - r x * (q x * m) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hr hb) (abs_nonneg _)
  · rw [h0 hb, mul_zero, zero_mul, abs_zero]
    positivity
end GroundTheory.Heights₂.Heights.SliceCutChain

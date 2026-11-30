-- Prove2me | Theorems.hex_3c.hex_34.Thm_ProbabilityTheory_tendsto_levyBandPath_levySmallJumpPath
-- name    : ProbabilityTheory.tendsto_levyBandPath_levySmallJumpPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-31T16:44:11.78803+00:00
-- url     : https://prove2.me/theorems/3c34d187-5b35-4c2a-9050-c61a3a1e7f85
-- title:
--   LeanLevy: ProbabilityTheory.tendsto_levyBandPath_levySmallJumpPath
-- statement:
--   Source-header theorem from the pinned LeanLevy library. The source section variables are declared in the preamble. Its original proof has not been transplanted or verified.
-- source:
--   https://github.com/slink/LeanLevy/blob/7e73fd9b23ad52956ec2756a815889a783131ce4/LeanLevy/RandomMeasure/LevyJumpPath.lean#L1392

import Init
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Definitions.hex_ea.hex_a2.Def_LeanLevy_Levy_CharacteristicExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
import Definitions.hex_0e.hex_1f.Def_LeanLevy_Levy_LevyKhintchineUniqueness
import Definitions.hex_34.hex_d0.Def_LeanLevy_RandomMeasure_LevyJumpPath
open MeasureTheory Complex ComplexConjugate Set Filter Topology Finset ProbabilityTheory
open scoped NNReal ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {K : ℕ → Ω → ℕ}
  {X : ℕ → ℕ → Ω → ℝ × ℝ} {ν : Measure ℝ} [SigmaFinite ν]
  {μ : Measure Ω} {A : Set ℝ}

theorem ProbabilityTheory.tendsto_levyBandPath_levySmallJumpPath
    (hd : IsPoissonPointFamily K X ((volume : Measure ℝ).prod ν) μ) (hν : IsLevyMeasure ν)
    {ω : Ω} (hω : ω ∈ levySmallJumpGoodSet hd hν) {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun j => levyBandPath K X ν (levyAnnulus (levyTruncationSeq hν j)) t ω)
      Filter.atTop (nhds (levySmallJumpPath hd hν t ω)) := by sorry

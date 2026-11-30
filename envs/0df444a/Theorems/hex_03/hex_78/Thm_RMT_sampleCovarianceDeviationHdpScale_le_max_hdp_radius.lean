-- Prove2me | Theorems.hex_03.hex_78.Thm_RMT_sampleCovarianceDeviationHdpScale_le_max_hdp_radius
-- name    : RMT.sampleCovarianceDeviationHdpScale_le_max_hdp_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:12.968692+00:00
-- url     : https://prove2.me/theorems/037848f3-24d6-52a3-926f-e57582e894b6
-- title:
--   RMT: sample Covariance Deviation Hdp Scale le max hdp radius
-- statement:
--   The RMT construction uses the sample Covariance Deviation Hdp Scale le max hdp radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3795-L3951
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3795-L3951

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.sampleCovarianceDeviationHdpScale_le_max_hdp_radius {m n : ℕ} (hm : 0 < m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t)
    (hK_lower : 1 / (4 * exp 1 ^ 2) ≤ K ^ 2) :
    2 * sampleCovarianceDeviationHdpScale m n K t ≤
      max ((twoSidedSubgaussianMatricesConstant * K ^ 2 * (√(n : ℝ) + t)) / √(m : ℝ))
        (((twoSidedSubgaussianMatricesConstant * K ^ 2 * (√(n : ℝ) + t)) /
          √(m : ℝ)) ^ 2) := by sorry

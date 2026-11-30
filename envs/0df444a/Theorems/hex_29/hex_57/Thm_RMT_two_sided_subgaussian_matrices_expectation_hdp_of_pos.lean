-- Prove2me | Theorems.hex_29.hex_57.Thm_RMT_two_sided_subgaussian_matrices_expectation_hdp_of_pos
-- name    : RMT.two_sided_subgaussian_matrices_expectation_hdp_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:01:08.568859+00:00
-- url     : https://prove2.me/theorems/2957f480-44a0-54fe-a116-d063ed14f4a3
-- title:
--   RMT: two sided subgaussian matrices expectation hdp of pos
-- statement:
--   HDP Remark 4.6.2 for positive dimensions.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L5048-L5057
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L5048-L5057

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

theorem RMT.two_sided_subgaussian_matrices_expectation_hdp_of_pos {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    two_sided_subgaussian_matrices_expectation_hdp A μ := by sorry

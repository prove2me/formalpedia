-- Prove2me | Theorems.hex_1f.hex_23.Thm_RMT_two_sided_subgaussian_matrices_hdp_of_pos
-- name    : RMT.two_sided_subgaussian_matrices_hdp_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:01:03.618837+00:00
-- url     : https://prove2.me/theorems/1f23d841-5149-5989-b755-b54bc638cecc
-- title:
--   RMT: two sided subgaussian matrices hdp of pos
-- statement:
--   HDP Theorem 4.6.1 for positive dimensions.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4719-L4742
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4719-L4742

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

theorem RMT.two_sided_subgaussian_matrices_hdp_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    two_sided_subgaussian_matrices_hdp A μ := by sorry

-- Prove2me | Theorems.hex_44.hex_9a.Thm_RMT_norm_subgaussian_matrices_hdp_of_pos
-- name    : RMT.norm_subgaussian_matrices_hdp_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:00:06.610869+00:00
-- url     : https://prove2.me/theorems/449abb07-55ff-539e-9d4c-23efa7a0c1fa
-- title:
--   RMT: norm subgaussian matrices hdp of pos
-- statement:
--   HDP Theorem 4.4.3 for positive dimensions, proved from the rectangular net tail bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4348-L4380
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4348-L4380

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

theorem RMT.norm_subgaussian_matrices_hdp_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    norm_subgaussian_matrices_hdp A μ := by sorry

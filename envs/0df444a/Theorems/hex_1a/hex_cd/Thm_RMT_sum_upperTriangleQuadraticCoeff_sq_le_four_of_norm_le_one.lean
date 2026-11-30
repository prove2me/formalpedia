-- Prove2me | Theorems.hex_1a.hex_cd.Thm_RMT_sum_upperTriangleQuadraticCoeff_sq_le_four_of_norm_le_one
-- name    : RMT.sum_upperTriangleQuadraticCoeff_sq_le_four_of_norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:57.225325+00:00
-- url     : https://prove2.me/theorems/1acda403-568c-5754-825c-fb115800994c
-- title:
--   RMT: sum upper Triangle Quadratic Coeff sq le four of norm le one
-- statement:
--   The RMT construction uses the sum upper Triangle Quadratic Coeff sq le four of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1997-L2012
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1997-L2012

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

theorem RMT.sum_upperTriangleQuadraticCoeff_sq_le_four_of_norm_le_one {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    (∑ p : UpperTriangleIndex n, upperTriangleQuadraticCoeff x p ^ 2) ≤ 4 := by sorry

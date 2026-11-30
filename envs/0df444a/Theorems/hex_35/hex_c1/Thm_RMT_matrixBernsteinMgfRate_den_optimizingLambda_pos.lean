-- Prove2me | Theorems.hex_35.hex_c1.Thm_RMT_matrixBernsteinMgfRate_den_optimizingLambda_pos
-- name    : RMT.matrixBernsteinMgfRate_den_optimizingLambda_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:00.062417+00:00
-- url     : https://prove2.me/theorems/35c12b34-982a-5d92-a9d5-ba89ea786686
-- title:
--   RMT: matrix Bernstein Mgf Rate den optimizing Lambda pos
-- statement:
--   The optimized `λ` is in the non-singular domain of HDP's scalar MGF rate.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L457-L463
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L457-L463

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
omit [MeasurableSpace Ω]

theorem RMT.matrixBernsteinMgfRate_den_optimizingLambda_pos
    {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    0 < 1 - |matrixBernsteinOptimizingLambda σ_sq K t| * K / 3 := by sorry

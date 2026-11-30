-- Prove2me | Theorems.hex_33.hex_73.Thm_RMT_matrixBernsteinMgfRate_den_optimizingLambda_eq
-- name    : RMT.matrixBernsteinMgfRate_den_optimizingLambda_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:34.0736+00:00
-- url     : https://prove2.me/theorems/3373cde6-d3ef-5459-8573-4495c77df15e
-- title:
--   RMT: matrix Bernstein Mgf Rate den optimizing Lambda eq
-- statement:
--   At HDP's optimizing value of `λ`, the denominator in `g(λ)` simplifies to
--   `σ² / (σ² + Kt/3)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L442-L453
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L442-L453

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

theorem RMT.matrixBernsteinMgfRate_den_optimizingLambda_eq
    {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    1 - |matrixBernsteinOptimizingLambda σ_sq K t| * K / 3 =
      σ_sq / (σ_sq + K * t / 3) := by sorry

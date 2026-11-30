-- Prove2me | Theorems.hex_11.hex_85.Thm_RMT_exp_largestEigenvalue_le_trace_exp
-- name    : RMT.exp_largestEigenvalue_le_trace_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:50.519881+00:00
-- url     : https://prove2.me/theorems/11850dcd-94ba-5385-b735-2fca027beffc
-- title:
--   RMT: exp largest Eigenvalue le trace exp
-- statement:
--   The trace exponential dominates the exponential of the largest eigenvalue.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1488-L1499
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1488-L1499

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

theorem RMT.exp_largestEigenvalue_le_trace_exp {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Real.exp (matrixLargestEigenvalue hn A) ≤ Matrix.trace (NormedSpace.exp A) := by sorry

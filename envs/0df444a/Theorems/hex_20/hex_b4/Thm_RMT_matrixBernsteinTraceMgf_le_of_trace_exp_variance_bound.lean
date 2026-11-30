-- Prove2me | Theorems.hex_20.hex_b4.Thm_RMT_matrixBernsteinTraceMgf_le_of_trace_exp_variance_bound
-- name    : RMT.matrixBernsteinTraceMgf_le_of_trace_exp_variance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:57.49999+00:00
-- url     : https://prove2.me/theorems/20b43c85-d08d-5fe4-b35d-f089bed70214
-- title:
--   RMT: matrix Bernstein Trace Mgf le of trace exp variance bound
-- statement:
--   The deterministic dimension-factor reduction in the trace-MGF proof.
--
--   The remaining hypothesis is the Lieb-recursion/individual-MGF estimate
--   `E tr exp(λS) ≤ tr exp(g(λ) V)`, where `V = ∑ᵢ E Xᵢ²`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1566-L1580
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1566-L1580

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

theorem RMT.matrixBernsteinTraceMgf_le_of_trace_exp_variance_bound {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hV : (matrixBernsteinVarianceMatrix μ X).IsHermitian)
    (hg : 0 ≤ matrixBernsteinMgfRate K l)
    (htrace_bound :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace
          (NormedSpace.exp (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X))) :
    matrixBernsteinTraceMgf μ X l ≤
      (n : ℝ) * Real.exp (matrixBernsteinMgfRate K l * matrixBernsteinVarianceProxy μ X) := by sorry

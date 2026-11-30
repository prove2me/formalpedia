-- Prove2me | Theorems.hex_14.hex_23.Thm_RMT_matrixBernstein_trace_exp_abs_le_ae_of_summands_isHermitian_norm_bound
-- name    : RMT.matrixBernstein_trace_exp_abs_le_ae_of_summands_isHermitian_norm_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:21.460891+00:00
-- url     : https://prove2.me/theorems/1423baf3-abeb-5f0a-b4ad-d0d903d47259
-- title:
--   RMT: matrix Bernstein trace exp abs le ae of summands is Hermitian norm bound
-- statement:
--   The trace-exponential integrand is a.e. bounded when the summands are a.e. Hermitian and
--   uniformly norm-bounded.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1934-L1966
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1934-L1966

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

theorem RMT.matrixBernstein_trace_exp_abs_le_ae_of_summands_isHermitian_norm_bound {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∀ᵐ ω ∂μ,
      |Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))| ≤
        (n : ℝ) * Real.exp (|l| * ((N : ℝ) * K)) := by sorry

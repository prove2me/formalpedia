-- Prove2me | Theorems.hex_24.hex_ff.Thm_RMT_matrixBernstein_trace_exp_nonneg_ae_of_summands_isHermitian_ae
-- name    : RMT.matrixBernstein_trace_exp_nonneg_ae_of_summands_isHermitian_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:16.044896+00:00
-- url     : https://prove2.me/theorems/24ffe849-a806-54b4-afb3-eb69e95e185a
-- title:
--   RMT: matrix Bernstein trace exp nonneg ae of summands is Hermitian ae
-- statement:
--   The trace Laplace-transform integrand is nonnegative a.e. under a.e. Hermitian summands.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1906-L1912
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1906-L1912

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

theorem RMT.matrixBernstein_trace_exp_nonneg_ae_of_summands_isHermitian_ae {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) (l : ℝ) :
    0 ≤ᵐ[μ] fun ω =>
      Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) := by sorry

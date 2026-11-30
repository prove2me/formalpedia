-- Prove2me | Theorems.hex_37.hex_3b.Thm_RMT_matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
-- name    : RMT.matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:35.481277+00:00
-- url     : https://prove2.me/theorems/373bc60b-95f9-512f-adc1-29e0dd026b5f
-- title:
--   RMT: matrix Bernstein Individual exp integrable of integrable norm bound
-- statement:
--   The individual matrix exponential in HDP Lemma 5.4.10 is integrable when the summand is
--   integrable and a.s. norm-bounded.
--
--   This is a finite-dimensional compactness argument: the continuous map `A ↦ exp(λA)` is bounded
--   on the closed ball containing the summand a.s.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L586-L608
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L586-L608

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

theorem RMT.matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound {n N : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ} (i : Fin N)
    (h_X_int : Integrable (X i) μ)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ := by sorry

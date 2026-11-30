-- Prove2me | Theorems.hex_0f.hex_11.Thm_RMT_matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope
-- name    : RMT.matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:43.306416+00:00
-- url     : https://prove2.me/theorems/0f111cdf-0f63-5757-82e7-9db258314a58
-- title:
--   RMT: matrix Bernstein Individual Mgf bounds of mgf Rate scalar envelope
-- statement:
--   All-summands version of the individual MGF bound at the HDP Bernstein rate, modulo the scalar
--   envelope.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1292-L1312
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1292-L1312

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

theorem RMT.matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hden : 0 ≤ 1 - |l| * K / 3) (hK : 0 ≤ K)
    (h_exp_int : ∀ i, Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : ∀ i, Integrable (X i) μ)
    (h_X2_int : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar :
      ∀ x : ℝ, |x| ≤ K →
        Real.exp (l * x) ≤ 1 + l * x + matrixBernsteinMgfRate K l * x ^ 2) :
    ∀ i,
      matrixBernsteinIndividualMgf μ X l i ≤
        NormedSpace.exp
          (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) := by sorry

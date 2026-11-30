-- Prove2me | Theorems.hex_32.hex_88.Thm_RMT_matrixBernsteinIndividualMgf_le_of_quadratic_envelope
-- name    : RMT.matrixBernsteinIndividualMgf_le_of_quadratic_envelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:27.351992+00:00
-- url     : https://prove2.me/theorems/328840cb-9b83-577a-9a85-b66c39852463
-- title:
--   RMT: matrix Bernstein Individual Mgf le of quadratic envelope
-- statement:
--   Expectation-level form of HDP Lemma 5.4.10 from a pointwise quadratic envelope.
--
--   The hypotheses isolate the two deterministic pieces of the scalar-to-matrix MGF proof:
--   `exp(λX) ⪯ 1 + λX + gX²` pointwise a.e., and
--   `1 + g E X² ⪯ exp(g E X²)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1052-L1114
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1052-L1114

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

theorem RMT.matrixBernsteinIndividualMgf_le_of_quadratic_envelope {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {l g : ℝ}
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (h_envelope :
      ∀ᵐ ω ∂μ,
        NormedSpace.exp (l • X i ω) ≤
          1 + l • X i ω + g • (X i ω) ^ 2)
    (hone_add_le_exp :
      1 + g • (∫ ω, (X i ω) ^ 2 ∂μ) ≤
        NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ)) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := by sorry

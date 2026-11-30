-- Prove2me | Theorems.hex_1e.hex_7e.Thm_RMT_matrixBernsteinVarianceMatrix_isHermitian_ae
-- name    : RMT.matrixBernsteinVarianceMatrix_isHermitian_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:18.088451+00:00
-- url     : https://prove2.me/theorems/1e7ee9fe-7c2f-5e15-b4d1-578dd41b4479
-- title:
--   RMT: matrix Bernstein Variance Matrix is Hermitian ae
-- statement:
--   The RMT construction uses the matrix Bernstein Variance Matrix is Hermitian ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L231-L248
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L231-L248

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

theorem RMT.matrixBernsteinVarianceMatrix_isHermitian_ae {n N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    (matrixBernsteinVarianceMatrix μ X).IsHermitian := by sorry

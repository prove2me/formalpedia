-- Prove2me | Theorems.hex_43.hex_02.Thm_RMT_matrixBernsteinSum_isHermitian_ae
-- name    : RMT.matrixBernsteinSum_isHermitian_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:36:46.722746+00:00
-- url     : https://prove2.me/theorems/430293ee-e77f-5241-838f-0315ddbc62d4
-- title:
--   RMT: matrix Bernstein Sum is Hermitian ae
-- statement:
--   The RMT construction uses the matrix Bernstein Sum is Hermitian ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1866-L1879
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1866-L1879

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

theorem RMT.matrixBernsteinSum_isHermitian_ae {n N : ℕ}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure Ω}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    ∀ᵐ ω ∂μ, (matrixBernsteinSum X ω).IsHermitian := by sorry

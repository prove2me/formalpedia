-- Prove2me | Theorems.hex_46.hex_3e.Thm_RMT_matrixBernsteinNormEventAESubsetUpperLower_of_summands_isHermitian_ae
-- name    : RMT.matrixBernsteinNormEventAESubsetUpperLower_of_summands_isHermitian_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:52.790832+00:00
-- url     : https://prove2.me/theorems/463ecbd6-3e9c-5bcd-98d4-f7ce32920592
-- title:
--   RMT: matrix Bernstein Norm Event AESubset Upper Lower of summands is Hermitian ae
-- statement:
--   HDP (5.15), derived from the a.e. Hermitian summand hypothesis.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2005-L2010
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2005-L2010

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

theorem RMT.matrixBernsteinNormEventAESubsetUpperLower_of_summands_isHermitian_ae {n N : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    matrixBernsteinNormEventAESubsetUpperLower μ hn X := by sorry

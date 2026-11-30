-- Prove2me | Theorems.hex_38.hex_95.Thm_RMT_matrixBernsteinIndividualMgf_piFamily
-- name    : RMT.matrixBernsteinIndividualMgf_piFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:15.4662+00:00
-- url     : https://prove2.me/theorems/3895fb4b-8344-58d2-ad02-a180bf28c8cc
-- title:
--   RMT: matrix Bernstein Individual Mgf pi Family
-- statement:
--   The RMT construction uses the matrix Bernstein Individual Mgf pi Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L136-L156
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L136-L156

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

theorem RMT.matrixBernsteinIndividualMgf_piFamily {n N : ℕ}
    (μs : Fin N → Measure (Matrix (Fin n) (Fin n) ℝ))
    [∀ i, IsProbabilityMeasure (μs i)] (l : ℝ) (i : Fin N) :
    matrixBernsteinIndividualMgf (Measure.pi μs) matrixBernsteinPiFamily l i =
      ∫ A : Matrix (Fin n) (Fin n) ℝ, NormedSpace.exp (l • A) ∂μs i := by sorry

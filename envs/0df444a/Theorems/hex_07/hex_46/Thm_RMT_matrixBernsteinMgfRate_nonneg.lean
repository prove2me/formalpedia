-- Prove2me | Theorems.hex_07.hex_46.Thm_RMT_matrixBernsteinMgfRate_nonneg
-- name    : RMT.matrixBernsteinMgfRate_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:23.225677+00:00
-- url     : https://prove2.me/theorems/0746beb8-b42b-5316-9f11-c59ac7bad2d4
-- title:
--   RMT: matrix Bernstein Mgf Rate nonneg
-- statement:
--   The RMT construction uses the matrix Bernstein Mgf Rate nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L298-L301
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L298-L301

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

theorem RMT.matrixBernsteinMgfRate_nonneg {K l : ℝ}
    (hden : 0 ≤ 1 - |l| * K / 3) :
    0 ≤ matrixBernsteinMgfRate K l := by sorry

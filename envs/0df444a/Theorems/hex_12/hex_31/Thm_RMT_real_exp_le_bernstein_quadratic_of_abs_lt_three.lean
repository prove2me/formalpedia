-- Prove2me | Theorems.hex_12.hex_31.Thm_RMT_real_exp_le_bernstein_quadratic_of_abs_lt_three
-- name    : RMT.real_exp_le_bernstein_quadratic_of_abs_lt_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:52.347416+00:00
-- url     : https://prove2.me/theorems/1231de33-d612-528e-9bf8-31cc97a43d88
-- title:
--   RMT: real exp le bernstein quadratic of abs lt three
-- statement:
--   The scalar Bernstein envelope used in HDP Lemma 5.4.10.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L338-L396
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L338-L396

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
omit [MeasurableSpace Ω]

theorem RMT.real_exp_le_bernstein_quadratic_of_abs_lt_three {u : ℝ} (hu : |u| < 3) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) / (1 - |u| / 3) := by sorry

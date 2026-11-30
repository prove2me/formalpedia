-- Prove2me | Theorems.hex_21.hex_9e.Thm_RMT_real_exp_le_taylor_four_add_abs_fifth_of_abs_le_three
-- name    : RMT.real_exp_le_taylor_four_add_abs_fifth_of_abs_le_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:47.495891+00:00
-- url     : https://prove2.me/theorems/219ef482-a9a9-504d-9cb4-880170ffd203
-- title:
--   RMT: real exp le taylor four add abs fifth of abs le three
-- statement:
--   The RMT construction uses the real exp le taylor four add abs fifth of abs le three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L304-L334
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L304-L334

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

theorem RMT.real_exp_le_taylor_four_add_abs_fifth_of_abs_le_three {u : ℝ}
    (hu : |u| ≤ 3) :
    Real.exp u ≤ (∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)) + |u| ^ 5 / 60 := by sorry

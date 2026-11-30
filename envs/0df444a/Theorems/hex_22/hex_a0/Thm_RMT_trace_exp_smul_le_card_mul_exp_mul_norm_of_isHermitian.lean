-- Prove2me | Theorems.hex_22.hex_a0.Thm_RMT_trace_exp_smul_le_card_mul_exp_mul_norm_of_isHermitian
-- name    : RMT.trace_exp_smul_le_card_mul_exp_mul_norm_of_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:53.675676+00:00
-- url     : https://prove2.me/theorems/22a0d3d8-7a40-5d79-ab29-365065a67855
-- title:
--   RMT: trace exp smul le card mul exp mul norm of is Hermitian
-- statement:
--   The deterministic dimension-factor step used after the matrix MGF recursion:
--   `tr exp(gV) ≤ n exp(g‖V‖)` for `g ≥ 0` and Hermitian `V`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1551-L1558
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1551-L1558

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

theorem RMT.trace_exp_smul_le_card_mul_exp_mul_norm_of_isHermitian {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.IsHermitian) {g : ℝ} (hg : 0 ≤ g) :
    Matrix.trace (NormedSpace.exp (g • V)) ≤ (n : ℝ) * Real.exp (g * ‖V‖) := by sorry

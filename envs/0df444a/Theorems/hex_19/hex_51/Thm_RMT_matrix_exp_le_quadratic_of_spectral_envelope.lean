-- Prove2me | Theorems.hex_19.hex_51.Thm_RMT_matrix_exp_le_quadratic_of_spectral_envelope
-- name    : RMT.matrix_exp_le_quadratic_of_spectral_envelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:36.621696+00:00
-- url     : https://prove2.me/theorems/19513199-449e-5e69-a401-40fda1cae366
-- title:
--   RMT: matrix exp le quadratic of spectral envelope
-- statement:
--   Scalar-to-matrix quadratic envelope used in HDP Lemma 5.4.10.
--
--   If the scalar inequality holds on the spectral interval controlled by `‖A‖ ≤ K`, then functional
--   calculus gives `exp(λA) ⪯ 1 + λA + gA²`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1181-L1209
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1181-L1209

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

theorem RMT.matrix_exp_le_quadratic_of_spectral_envelope {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {K l g : ℝ}
    (hA : A.IsHermitian) (hK : 0 ≤ K) (hAnorm : ‖A‖ ≤ K)
    (hscalar : ∀ x : ℝ, |x| ≤ K → Real.exp (l * x) ≤ 1 + l * x + g * x ^ 2) :
    NormedSpace.exp (l • A) ≤ 1 + l • A + g • A ^ 2 := by sorry

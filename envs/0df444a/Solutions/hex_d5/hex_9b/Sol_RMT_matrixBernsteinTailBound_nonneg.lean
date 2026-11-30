-- Prove2me | solution 1 for RMT.matrixBernsteinTailBound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:39:01.550466+00:00
-- url     : https://prove2.me/submissions/1729cd0b-705f-444c-bccd-648d8a0008a2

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
namespace RMT
theorem _root_.solution (n : ℕ) (σ_sq K t : ℝ) :
    0 ≤ matrixBernsteinTailBound n σ_sq K t := by
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hexp : 0 ≤ Real.exp (-(t ^ 2 / 2) / (σ_sq + K * t / 3)) :=
    le_of_lt (Real.exp_pos _)
  exact mul_nonneg (mul_nonneg htwo hn) hexp
end RMT

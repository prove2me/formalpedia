-- Prove2me | solution 1 for LipschitzConcentration.lipschitz_linear_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:25:08.942138+00:00
-- url     : https://prove2.me/submissions/a0ba79cd-0cca-4c4d-866a-28030386b79b

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}
namespace LipschitzConcentration
theorem _root_.solution (f : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzWith (Real.toNNReal L) f) (w : Fin n → ℝ) :
    |f w| ≤ |f 0| + L * ‖w‖ := by
  have h1 : |f w - f 0| ≤ L * ‖w - 0‖ := by
    have := hf.dist_le_mul w 0
    simp only [Real.dist_eq] at this
    calc |f w - f 0| ≤ ↑(Real.toNNReal L) * dist w 0 := this
      _ = L * dist w 0 := by rw [Real.coe_toNNReal L hL]
      _ = L * ‖w - 0‖ := by rw [dist_eq_norm]
  calc |f w| = |f w - f 0 + f 0| := by ring_nf
    _ ≤ |f w - f 0| + |f 0| := abs_add_le _ _
    _ ≤ L * ‖w - 0‖ + |f 0| := by linarith
    _ = |f 0| + L * ‖w‖ := by simp only [sub_zero]; ring
end LipschitzConcentration

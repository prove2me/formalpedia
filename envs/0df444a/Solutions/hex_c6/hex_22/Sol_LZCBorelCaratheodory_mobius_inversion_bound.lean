-- Prove2me | solution 1 for LZCBorelCaratheodory.mobius_inversion_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:52:59.754146+00:00
-- url     : https://prove2.me/submissions/bdef3a00-e0e0-46a9-8d2c-c5eea416a899

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Theorems.hex_d6.hex_5c.Thm_LZCBorelCaratheodory_mobius_norm_formula
import Theorems.hex_00.hex_a9.Thm_LZCBorelCaratheodory_norm_lt_one_of_div_eq

set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section
namespace LZCBorelCaratheodory
theorem _root_.solution (a : ℝ) (ha : 0 < a) (w : ℂ)
    (hw_re : w.re < a) (y : ℂ)
    (hdenom : (2 * a : ℂ) - w ≠ 0)
    (heq : w / ((2 * a : ℂ) - w) = y) :
    ‖w‖ ≤ (2 * a) * (‖y‖ / (1 - ‖y‖)) := by
  -- Step 1: Show |y| < 1 using the helper lemma
  have y_bound : ‖y‖ < 1 := norm_lt_one_of_div_eq a ha w y hw_re heq
  -- Step 2: Show y ≠ -1 from |y| < 1
  have y_ne_neg_one : y ≠ -1 := by
    intro h
    have : ‖y‖ = 1 := by simp [h, norm_neg]
    linarith
  -- Step 3: Apply mobius_norm_formula
  have w_norm_eq := mobius_norm_formula a ha w y hdenom heq y_ne_neg_one
  -- Step 4: Reverse triangle inequality: 1 - ‖y‖ ≤ ‖1 + y‖
  -- Direct proof using triangle inequality
  have reverse_triangle : 1 - ‖y‖ ≤ ‖1 + y‖ := by
    have h1 : ‖(1 : ℂ)‖ = 1 := by simp
    have h2 : (1 : ℂ) = (1 + y) + (-y) := by ring
    have h3 : ‖(1 : ℂ)‖ ≤ ‖1 + y‖ + ‖-y‖ := by
      conv_lhs => rw [h2]
      exact norm_add_le (1 + y) (-y)
    have h4 : ‖-y‖ = ‖y‖ := norm_neg y
    linarith
  -- Step 5: Conclude
  calc ‖w‖
      = (2 * a) * ‖y‖ / ‖1 + y‖ := w_norm_eq
    _ ≤ (2 * a) * ‖y‖ / (1 - ‖y‖) := by
        apply div_le_div_of_nonneg_left
        · exact mul_nonneg (by linarith : 0 ≤ 2 * a) (norm_nonneg y)
        · linarith
        · exact reverse_triangle
    _ = (2 * a) * (‖y‖ / (1 - ‖y‖)) := by rw [mul_div_assoc]
end LZCBorelCaratheodory

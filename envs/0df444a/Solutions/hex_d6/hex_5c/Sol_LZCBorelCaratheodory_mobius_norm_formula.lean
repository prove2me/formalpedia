-- Prove2me | solution 1 for LZCBorelCaratheodory.mobius_norm_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:40:42.696271+00:00
-- url     : https://prove2.me/submissions/f433e3b6-caa8-41bd-887d-ebaa25f5ace9

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory

set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section
namespace LZCBorelCaratheodory
theorem _root_.solution (a : ℝ) (ha : 0 < a) (w y : ℂ)
    (hdenom : (2 * a : ℂ) - w ≠ 0)
    (heq : w / ((2 * a : ℂ) - w) = y)
    (hy_ne : y ≠ -1) :
    ‖w‖ = (2 * a) * ‖y‖ / ‖1 + y‖ := by
  -- From w / (2a - w) = y, derive w = y * (2a - w) by multiplying both sides
  have w_eq : w = y * ((2 * a : ℂ) - w) := by
    rw [div_eq_iff hdenom] at heq
    exact heq
  -- Expand: w = 2ay - yw, so w + yw = 2ay, thus w(1+y) = 2ay
  have w_times_one_plus_y : w * (1 + y) = (2 * a : ℂ) * y := by
    linear_combination w_eq
  -- Divide by (1 + y) to get w = 2ay / (1+y)
  have one_plus_y_ne_zero : (1 : ℂ) + y ≠ 0 := by
    intro h
    have : y = -1 := by
      linear_combination h
    exact hy_ne this
  have w_formula : w = (2 * a : ℂ) * y / (1 + y) := by
    rw [eq_div_iff one_plus_y_ne_zero]
    exact w_times_one_plus_y
  -- Take norms
  calc ‖w‖
      = ‖(2 * a : ℂ) * y / (1 + y)‖ := by rw [w_formula]
    _ = ‖(2 * a : ℂ) * y‖ / ‖1 + y‖ := norm_div _ _
    _ = ‖(2 * a : ℂ)‖ * ‖y‖ / ‖1 + y‖ := by rw [norm_mul]
    _ = (2 * a) * ‖y‖ / ‖1 + y‖ := by
        have h : ‖(2 * a : ℂ)‖ = 2 * a := by
          norm_cast
          exact abs_of_pos (by linarith : 0 < 2 * a)
        rw [h]
end LZCBorelCaratheodory

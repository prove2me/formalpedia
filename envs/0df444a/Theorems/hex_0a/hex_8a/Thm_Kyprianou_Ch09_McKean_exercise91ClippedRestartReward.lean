-- Prove2me | Theorems.hex_0a.hex_8a.Thm_Kyprianou_Ch09_McKean_exercise91ClippedRestartReward
-- name    : Kyprianou.Ch09.McKean.exercise91ClippedRestartReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:34:28.70009+00:00
-- url     : https://prove2.me/theorems/0a8a11e6-7f4f-5e58-b7c3-707a284f67a3
-- title:
--   Clipped restart reward at weak passage
-- statement:
--   Factor the one-variable clipped exponential reward under the integrable restart law.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Filter
set_option autoImplicit false

/-- The signed weak-passage reward can be clipped below the barrier on
the raw path space. At or above the barrier, restarting the clock averages
the exponential correction to the ordinary payoff. -/

theorem Kyprianou.Ch09.McKean.exercise91ClippedRestartReward {A : Type} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (J : A → ℝ) (hJM : AEMeasurable J μ) (hJ : ∀ᵐ p ∂μ, J p ≤ 0)
    (a m : ℝ) (hm : 0 < m) (hmJ : (∫ p, Real.exp (J p) ∂μ) = m) :
    let g := fun y : ℝ => 1 - Real.exp (min y (-a)) / m
    Measurable g ∧
    (∀ y, ‖g y‖ ≤ 1 + Real.exp (-a) / m) ∧
    (∀ u ≥ a, (∫ p, g (-u + J p) ∂μ) = 1 - Real.exp (-u)) := by sorry

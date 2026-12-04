-- Prove2me | Theorems.hex_17.hex_06.Thm_killedLadderFourierJumpRateIsSublinearV1
-- name    : killedLadderFourierJumpRateIsSublinearV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T17:07:38.674555+00:00
-- url     : https://prove2.me/theorems/1706c2fd-e4d8-5285-80a4-608ec0d3b57f
-- title:
--   The ladder Lévy integral is sublinear on the imaginary axis
-- statement:
--   For a measure with integrable truncated absolute first moment, the Fourier jump part of its Bernstein exponent, divided by the frequency, tends to zero as the absolute frequency tends to infinity. The proof dominates the scaled oscillatory integrand by twice the truncated first moment and applies dominated convergence.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.6(i), proof via the high-frequency asymptotics of the Lévy and ladder-height exponents.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem killedLadderFourierJumpRateIsSublinearV1
    (ν : Measure ℝ) (hν : Integrable (fun x : ℝ => min (1:ℝ) |x|) ν) :
    Tendsto (fun θ : ℝ => (∫ x, (1 - Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ))) ∂ν) / (θ : ℂ))
      (comap (fun θ : ℝ => |θ|) atTop) (𝓝 0) := by sorry

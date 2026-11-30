-- Prove2me | Theorems.hex_30.hex_71.Thm_Kyprianou_Ch06_discountedRightEndpointRiemannLimit
-- name    : Kyprianou.Ch06.discountedRightEndpointRiemannLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:32:48.24776+00:00
-- url     : https://prove2.me/theorems/30715e23-b697-5994-9e19-d0d7be1a9124
-- title:
--   Discounted right endpoint Riemann convergence on the positive half-line
-- statement:
--   Prove convergence of right endpoint Riemann sums over the positive half-line under a global square-root singularity times exponential majorant. Represent the sums as integrals of measurable ceiling-step functions, dominate by the integrable power-exponential envelope and apply dominated convergence.
-- source:
--   Kyprianou (2006), Exercise 6.8, independent discrete-to-continuous proof

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set Filter Function
open scoped Topology ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem discountedRightEndpointRiemannLimit (f : Real → Real) (hf : ContinuousOn f (Ioi 0))
    (C p : Real) (hC : 0 ≤ C) (hp : 0 < p)
    (hb : ∀ t : Real, 0<t → ‖f t‖ ≤ C*t^(- (1/2 : Real))*Real.exp (-p*t))
    (h : Nat → Real) (hh : ∀ n, 0<h n) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k : Nat, h n*f ((k+1:Nat)*h n)) atTop
      (𝓝 (∫ t in Ioi (0:Real), f t ∂volume)) := by
  sorry
end Kyprianou.Ch06

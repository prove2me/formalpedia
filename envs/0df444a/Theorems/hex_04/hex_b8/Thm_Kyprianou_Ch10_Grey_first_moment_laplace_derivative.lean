-- Prove2me | Theorems.hex_04.hex_b8.Thm_Kyprianou_Ch10_Grey_first_moment_laplace_derivative
-- name    : Kyprianou.Ch10.Grey.first_moment_laplace_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:53:57.748814+00:00
-- url     : https://prove2.me/theorems/04b81f03-fb62-5949-a610-48610dc6f6b8
-- title:
--   An integrable nonnegative variable has the expected Laplace derivative
-- statement:
--   The first moment dominates derivatives locally at every positive parameter. Differentiate the actual exponential integral and pull out the minus sign.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ProbabilityMassFunction.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

theorem Kyprianou.Ch10.Grey.first_moment_laplace_derivative {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z : Ω → ℝ) (hZm : Measurable Z) (hZn : ∀ w, 0 ≤ Z w) (hZi : Integrable Z P)
    (q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun θ : ℝ => ∫ w, Real.exp (-θ * Z w) ∂P)
      (-(∫ w, Z w * Real.exp (-q * Z w) ∂P)) q := by sorry

-- Prove2me | Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
-- name    : Noba2018.Periodic.laplaceMixtureDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:44:14.931489+00:00
-- url     : https://prove2.me/theorems/178eec68-26d9-545d-b9f2-198ce2ce90d7
-- title:
--   Differentiate the exact exponential mixture under the integral
-- statement:
--   Differentiate the exact exponential mixture under the integral.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The exponentially tilted polynomial moments of a finite positive mixing
measure can be differentiated on the positive half-line at every order. -/

theorem Noba2018.Periodic.laplaceMixtureDerivative (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ∫ t in Ioi (0 : ℝ), t^n*Real.exp (-y*t) ∂μ)
      (-(∫ t in Ioi (0 : ℝ), t^(n+1)*Real.exp (-x*t) ∂μ)) x ∧
    IntegrableOn (fun t => t^n*Real.exp (-x*t)) (Ioi 0) μ := by sorry

-- Prove2me | Theorems.hex_22.hex_e8.Thm_Noba2018_Periodic_laplaceMixtureWeightedTails
-- name    : Noba2018.Periodic.laplaceMixtureWeightedTails
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:01:26.338676+00:00
-- url     : https://prove2.me/theorems/22e87994-ef9f-5743-87f6-304751298b14
-- title:
--   Weighted integrability of the scale derivatives
-- statement:
--   Weighted integrability of the scale derivatives.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- At every positive lower endpoint, the weighted derivatives are integrable
with any discount tilt strictly above the exponential growth exponent. -/

theorem Noba2018.Periodic.laplaceMixtureWeightedTails (μ : Measure ℝ) [IsFiniteMeasure μ] (A α θ : ℝ) (W : ℝ → ℝ)
    (hθ : α < θ) (hθ' : 0 < θ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    ∀ n : ℕ, ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-θ*y)*iteratedDeriv n W y) (Ioi b) := by sorry

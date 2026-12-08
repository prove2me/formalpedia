-- Prove2me | Theorems.hex_01.hex_e4.Thm_Noba2018_Periodic_laplaceMixtureResolvent
-- name    : Noba2018.Periodic.laplaceMixtureResolvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:43:38.139484+00:00
-- url     : https://prove2.me/theorems/01e47e7a-4192-5f13-b838-eba4d7b61a52
-- title:
--   Laplace mixture resolvent
-- statement:
--   Compute the real Laplace transform of an exponential minus a finite completely monotone mixture.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

/-- The Laplace transform of an exponential mixture is its Stieltjes mass. -/

theorem Noba2018.Periodic.laplaceMixtureResolvent (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 < t)
    (s : ℝ) (hs : 0 < s) :
    let M (x : ℝ) := ∫ t, Real.exp (-t*x) ∂μ
    IntegrableOn (fun x => Real.exp (-s*x)*M x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*M x) = ∫ t, (s+t)⁻¹ ∂μ := by sorry

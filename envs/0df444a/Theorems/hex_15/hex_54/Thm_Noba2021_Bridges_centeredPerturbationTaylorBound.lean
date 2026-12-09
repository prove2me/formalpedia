-- Prove2me | Theorems.hex_15.hex_54.Thm_Noba2021_Bridges_centeredPerturbationTaylorBound
-- name    : Noba2021.Bridges.centeredPerturbationTaylorBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:24:32.313746+00:00
-- url     : https://prove2.me/theorems/155413ce-6904-5f38-8fdb-71fc40870f9d
-- title:
--   Taylor error under a centered independent perturbation
-- statement:
--   The centered increment cancels the affine term, leaving a quadratic expectation bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

theorem Noba2021.Bridges.centeredPerturbationTaylorBound (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (x d C : ℝ) (hC : 0 ≤ C) (hf : Measurable f)
    (hI : Integrable (fun y : ℝ => y) μ) (hE : ∫ y, y ∂μ = 0)
    (hQ : Integrable (fun y : ℝ => y^2) μ)
    (h : ∀ y, |f (x+y)-f x-d*y| ≤ C*y^2) :
    |(∫ y, f (x+y) ∂μ)-f x| ≤ C*(∫ y, y^2 ∂μ) := by sorry

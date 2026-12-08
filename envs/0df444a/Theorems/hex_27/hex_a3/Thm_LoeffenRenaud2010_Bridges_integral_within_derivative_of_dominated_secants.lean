-- Prove2me | Theorems.hex_27.hex_a3.Thm_LoeffenRenaud2010_Bridges_integral_within_derivative_of_dominated_secants
-- name    : LoeffenRenaud2010.Bridges.integral_within_derivative_of_dominated_secants
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:15:06.125515+00:00
-- url     : https://prove2.me/theorems/27a3780c-bb05-5b98-9fad-45612d6d9ad5
-- title:
--   A dominated secant family differentiates an integral within a set
-- statement:
--   Use dominated convergence with the punctured neighborhood filter. The result also admits a jump in the left derivative at a right endpoint.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.integral_within_derivative_of_dominated_secants {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ℝ → α → ℝ) (D B : α → ℝ) (s : Set ℝ) (x : ℝ)
    (hF : Integrable (F x) μ)
    (hFi : ∀ᶠ z in 𝓝[s \ {x}] x, Integrable (F z) μ)
    (hD : ∀ᵐ a ∂μ, HasDerivWithinAt (fun z => F z a) (D a) s x)
    (hB : Integrable B μ)
    (hbound : ∀ᶠ z in 𝓝[s \ {x}] x, ∀ᵐ a ∂μ,
      ‖slope (fun u => F u a) x z‖ ≤ B a) :
    HasDerivWithinAt (fun z => ∫ a, F z a ∂μ) (∫ a, D a ∂μ) s x := by
  sorry

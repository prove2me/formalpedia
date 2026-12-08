-- Prove2me | Theorems.hex_2e.hex_eb.Thm_Noba2018_Periodic_tiltedEndpointCoefficient
-- name    : Noba2018.Periodic.tiltedEndpointCoefficient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:33:27.516664+00:00
-- url     : https://prove2.me/theorems/2eeb5d13-2d6b-53ce-9f08-e3afce1dd9a6
-- title:
--   tilted Endpoint Coefficient
-- statement:
--   tilted Endpoint Coefficient for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Theorems.hex_db.hex_b8.Thm_Noba2018_Periodic_tiltedEndpointBalance

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Identify the coefficient of the increasing exponential after integrating
the fixed-window derivative by parts. -/

theorem Noba2018.Periodic.tiltedEndpointCoefficient {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hθ : 0 < phi L (q+r)) (hRoot : L.ψ (phi L (q+r)) = q+r)
    (hWc : ContinuousOn W (Ici 0))
    (hW : ∀ u > 0, HasDerivAt W (deriv W u) u)
    (hDpos : ∀ u > 0, 0 ≤ deriv W u) :
    let θ := phi L (q+r)
    let C := θ*g L q r W b
    IntervalIntegrable (deriv W) volume 0 b ∧
    θ-r*W 0-r*(∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*deriv W u) =
      Real.exp (-θ*b)*C/θ := by sorry

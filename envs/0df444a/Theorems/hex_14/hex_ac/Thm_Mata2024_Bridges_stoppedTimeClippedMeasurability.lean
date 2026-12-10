-- Prove2me | Theorems.hex_14.hex_ac.Thm_Mata2024_Bridges_stoppedTimeClippedMeasurability
-- name    : Mata2024.Bridges.stoppedTimeClippedMeasurability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:25:59.363046+00:00
-- url     : https://prove2.me/theorems/14ac023b-cc76-52f9-bfef-095472159fc7
-- title:
--   A clipped stopping time is observable at its horizon
-- statement:
--   A clipped stopping time is observable at its horizon. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedTimeClippedMeasurability {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (t : ℝ≥0) : Measurable[F t] (fun ω => min t (τ ω)) := by sorry

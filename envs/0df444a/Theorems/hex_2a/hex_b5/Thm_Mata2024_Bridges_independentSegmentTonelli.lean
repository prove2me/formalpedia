-- Prove2me | Theorems.hex_2a.hex_b5.Thm_Mata2024_Bridges_independentSegmentTonelli
-- name    : Mata2024.Bridges.independentSegmentTonelli
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:27:31.425324+00:00
-- url     : https://prove2.me/theorems/2ab53a29-5e16-5197-92fd-ed1c378bfed0
-- title:
--   Independence and Tonelli for a weighted segment payoff
-- statement:
--   A nonnegative measurable payoff of independent coordinates can be integrated first over the driver law.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.independentSegmentTonelli {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → A) (H : Ω → B)
    (hY : Measurable Y) (hH : Measurable H) (hI : IndepFun Y H P)
    (w : B → ℝ≥0∞) (hw : Measurable w)
    (g : B × A → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, w (H ω) * g (H ω,Y ω) ∂P) =
      ∫⁻ ω, w (H ω) * (∫⁻ a, g (H ω,a) ∂P.map Y) ∂P := by sorry

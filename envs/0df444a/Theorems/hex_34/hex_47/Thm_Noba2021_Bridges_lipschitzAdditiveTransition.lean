-- Prove2me | Theorems.hex_34.hex_47.Thm_Noba2021_Bridges_lipschitzAdditiveTransition
-- name    : Noba2021.Bridges.lipschitzAdditiveTransition
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:24:08.425119+00:00
-- url     : https://prove2.me/theorems/3447d3ca-f583-59cd-b112-29b3b8b83ac1
-- title:
--   Additive transition preserves the Lipschitz constant
-- statement:
--   Integrable increments give integrable translated payoffs and preserve the uniform Lipschitz bound in expectation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.lipschitzAdditiveTransition {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Integrable Z P) (f : ℝ → ℝ) (K : ℝ≥0)
    (hf : LipschitzWith K f) :
    (∀ x, Integrable (fun ω => f (x+Z ω)) P) ∧
    LipschitzWith K (fun x => ∫ ω, f (x+Z ω) ∂P) := by sorry

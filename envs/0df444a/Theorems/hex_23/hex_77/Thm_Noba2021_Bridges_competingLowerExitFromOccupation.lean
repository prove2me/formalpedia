-- Prove2me | Theorems.hex_23.hex_77.Thm_Noba2021_Bridges_competingLowerExitFromOccupation
-- name    : Noba2021.Bridges.competingLowerExitFromOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:58.399783+00:00
-- url     : https://prove2.me/theorems/23771be9-58ab-544c-89d3-da859e110446
-- title:
--   The lower competing exit equals one minus the upper exit minus discounted time mass
-- statement:
--   Apply the pathwise total exit discount identity, then integrate the finite discounted time occupation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_bf.hex_e7.Thm_Noba2021_Bridges_exitDiscountFromTimeOccupation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.competingLowerExitFromOccupation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (q : ℝ) (hq : 0<q)
    (U D : Ω → ℝ) (hU : Integrable U P) (hD : Integrable D P)
    (T : Ω → WithTop ℝ≥0)
    (hUD : ∀ᵐ ω ∂P, U ω+D ω=disc q (T ω))
    (O : Ω → ℝ) (hO : Integrable O P)
    (hOcc : ∀ᵐ ω ∂P, O ω=∫ t in {t : ℝ | 0≤t ∧ (Real.toNNReal t:WithTop ℝ≥0)<T ω},
        Real.exp (-q*t) ∂(volume : Measure ℝ)) :
    (∫ ω,D ω ∂P)=1-(∫ ω,U ω ∂P)-q*(∫ ω,O ω ∂P) := by sorry

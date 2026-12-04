-- Prove2me | Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
-- name    : simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:24:08.23791+00:00
-- url     : https://prove2.me/theorems/41c04cc2-fdbc-53a2-8886-2d9371e3dc07
-- title:
--   Both regular ladder clocks share the completed natural filtration
-- statement:
--   Both regular ladder clocks may be taken on the same completed natural filtration, since process reflection preserves the coordinate sigma fields.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.6(i).

import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Mathlib.Tactic
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

theorem simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0)) :
    ∃ (F : Filtration NNReal m) (L D : NNReal → Ω → NNReal),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t=0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X L ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) (fun t w => -X t w) D := by sorry

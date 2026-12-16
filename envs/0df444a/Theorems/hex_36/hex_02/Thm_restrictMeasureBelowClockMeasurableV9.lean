-- Prove2me | Theorems.hex_36.hex_02.Thm_restrictMeasureBelowClockMeasurableV9
-- name    : restrictMeasureBelowClockMeasurableV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:19:21.47947+00:00
-- url     : https://prove2.me/theorems/360268a8-05cc-5e7b-8f9a-788aa07b08a7
-- title:
--   Measurably stop a random measure at its clock
-- statement:
--   The restriction of a measure to points strictly before a given clock value is jointly measurable in the measure and the clock value.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem restrictMeasureBelowClockMeasurableV9
    {E : Type} [MeasurableSpace E]
    (clock : E → NNReal) (hClock : Measurable clock)
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l) :
    Measurable (fun z : Measure E × WithTop NNReal =>
      z.1.restrict {a | (clock a : WithTop NNReal) < z.2}) := by sorry

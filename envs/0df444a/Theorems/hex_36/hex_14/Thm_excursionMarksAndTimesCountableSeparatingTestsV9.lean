-- Prove2me | Theorems.hex_36.hex_14.Thm_excursionMarksAndTimesCountableSeparatingTestsV9
-- name    : excursionMarksAndTimesCountableSeparatingTestsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:49:21.559127+00:00
-- url     : https://prove2.me/theorems/36143c08-10ed-5075-9e1e-8d1229aa55f7
-- title:
--   Countable measurable tests separate time-labelled excursion marks
-- statement:
--   A countable family of measurable binary path tests distinguishes any two time-labelled excursion marks, even though the path is defined at uncountably many times.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem excursionMarksAndTimesCountableSeparatingTestsV9 :
    ∃ C : Nat → Set (NNReal × ExcursionMarkV2), (∀ i, MeasurableSet (C i)) ∧
      ∀ a b : NNReal × ExcursionMarkV2, (∀ i, a ∈ C i ↔ b ∈ C i) → a = b := by sorry

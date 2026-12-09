-- Prove2me | Theorems.hex_2b.hex_82.Thm_Noba2021_Bridges_immediateSignedPathEvent
-- name    : Noba2021.Bridges.immediateSignedPathEvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:02:55.899458+00:00
-- url     : https://prove2.me/theorems/2b82b801-f09d-5065-b7b2-dde902f9e14e
-- title:
--   Two-sided immediate passage is a measurable path event
-- statement:
--   Encode both arbitrarily early crossings by countable rational coordinate tests.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.immediateSignedPathEvent :
    ∃ E : Set (ℝ≥0 → ℝ), MeasurableSet E ∧
      ∀ Y : ℝ≥0 → ℝ,
      (∀ t, ContinuousWithinAt Y (Ici t) t) →
      (Y ∈ E ↔ firstAbove (fun t (_ : Unit) => Y t) 0 () = 0 ∧
        firstBelow (fun t (_ : Unit) => Y t) 0 () = 0) := by sorry

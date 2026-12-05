-- Prove2me | Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
-- name    : Kyprianou.Ch08.StageB.borelRightContinuousEvaluationFromDenseSamplesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:15:56.40065+00:00
-- url     : https://prove2.me/theorems/2d995301-c03d-52c8-b0b6-74e5e63f9cea
-- title:
--   Borel time evaluation from countable dense path observations
-- statement:
--   A single measurable evaluation map reconstructs each value of every right-continuous path from its samples on a fixed countable dense time sequence, even when the time arguments vary.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Topology Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.borelRightContinuousEvaluationFromDenseSamplesV1 (d : ℕ → ℝ≥0) (hd : DenseRange d) :
    ∃ Eval : ℝ≥0 × (ℕ → ℝ) → ℝ, Measurable Eval ∧
      ∀ (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t, Eval (t, fun k => f (d k)) = f t := by sorry

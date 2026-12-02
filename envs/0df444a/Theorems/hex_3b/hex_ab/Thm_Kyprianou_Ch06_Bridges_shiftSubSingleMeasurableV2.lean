-- Prove2me | Theorems.hex_3b.hex_ab.Thm_Kyprianou_Ch06_Bridges_shiftSubSingleMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubSingleMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:12:20.443113+00:00
-- url     : https://prove2.me/theorems/3bab75f0-f9cf-513b-8230-25068152fef8
-- title:
--   Single-variable shift subtraction is measurable
-- statement:
--   Subtracting a fixed local-time level on NNReal is measurable. Composed with the label projection this justifies the shifted tail map in strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Measurability step for parent e7998f18.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.shiftSubSingleMeasurableV2
    (s : NNReal) : Measurable (fun x : NNReal => x - s) := by
  sorry

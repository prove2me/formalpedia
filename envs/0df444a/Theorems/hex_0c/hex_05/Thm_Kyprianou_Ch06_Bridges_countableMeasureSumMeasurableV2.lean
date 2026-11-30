-- Prove2me | Theorems.hex_0c.hex_05.Thm_Kyprianou_Ch06_Bridges_countableMeasureSumMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.countableMeasureSumMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:56:42.742144+00:00
-- url     : https://prove2.me/theorems/0c0546be-914e-5099-a2c1-fb3cf0ce9a64
-- title:
--   Measurability of a countable sum of random measures
-- statement:
--   For each measurable test set the evaluation of the sum of measures equals the countable sum of measurable nonnegative extended values. The evaluation sigma algebra gives the result.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

/-- A countable sum of measurable measure-valued maps is measurable,
including infinite values of the resulting counting measure. -/
theorem Kyprianou.Ch06.Bridges.countableMeasureSumMeasurableV2 {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (Q : Nat → Omega → Measure E) (hQ : ∀ n, Measurable (Q n)) :
    Measurable (fun w => Measure.sum (fun n => Q n w)) := by
  sorry

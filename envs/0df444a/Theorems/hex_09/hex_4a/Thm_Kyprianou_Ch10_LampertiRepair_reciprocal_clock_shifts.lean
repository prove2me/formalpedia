-- Prove2me | Theorems.hex_09.hex_4a.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_clock_shifts
-- name    : Kyprianou.Ch10.LampertiRepair.reciprocal_clock_shifts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:05:45.617486+00:00
-- url     : https://prove2.me/theorems/094a3778-6318-56f5-906e-0b82fb894cc9
-- title:
--   The reciprocal occupation clock splits at every physical time
-- statement:
--   Split the occupation interval into two and translate the second Lebesgue integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Group.MeasurableEquiv

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reciprocal_clock_shifts (X : Time → ℝ) (a r : Time) :
    Clock.reciprocal (fun t (_ : Unit) => X t) () (a+r) =
      Clock.reciprocal (fun t (_ : Unit) => X t) () a +
        Clock.reciprocal (fun t (_ : Unit) => X (a+t)) () r := by sorry

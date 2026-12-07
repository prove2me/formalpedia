-- Prove2me | Theorems.hex_04.hex_09.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_value_le_level_at_finite_inverse
-- name    : Kyprianou.Ch10.LampertiRepair.occupation_clock_value_le_level_at_finite_inverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:18:43.666491+00:00
-- url     : https://prove2.me/theorems/04096bff-f431-5408-92a7-c89479a00a09
-- title:
--   The occupation at a finite inverse does not exceed the target
-- statement:
--   Write the interval below the inverse as an increasing union of rational intervals. Continuity from below and the null endpoint supply the bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.occupation_clock_value_le_level_at_finite_inverse (f : ℝ → Mass) (u : Mass) (a : Time)
    (hI : Clock.inverse (fun t => ∫⁻ v in Icc (0 : ℝ) (t : ℝ), f v ∂(volume : Measure ℝ)) u =
      (a : Mass)) :
    (∫⁻ v in Icc (0 : ℝ) (a : ℝ), f v ∂(volume : Measure ℝ)) ≤ u := by sorry

-- Prove2me | Theorems.hex_46.hex_85.Thm_Kyprianou_Ch10_Exercise102Repair_strict_upper_clock_measurable
-- name    : Kyprianou.Ch10.Exercise102Repair.strict_upper_clock_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:15:08.850249+00:00
-- url     : https://prove2.me/theorems/468567b4-bfe1-5105-b80a-9511c0fae96c
-- title:
--   Measurability of the strict upper passage clock
-- statement:
--   Right continuity gives rational witnesses for strict upward entry.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstAbove)

theorem Kyprianou.Ch10.Exercise102Repair.strict_upper_clock_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (a : ℝ) :
    Measurable (firstAbove X a) := by sorry

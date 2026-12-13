-- Prove2me | solution 2 for HsVirial.measurableSet_testAxisIntersection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:58.179213+00:00
-- url     : https://prove2.me/submissions/dba3f3d3-769e-45c4-82e5-08150d6d3d08

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
theorem solution (s : ℝ) :
    MeasurableSet (testAxisIntersection s) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold testAxisIntersection; first | fun_prop | continuity | measurability | simp_all | aesop)

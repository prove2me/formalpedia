-- Prove2me | solution 2 for HsVirial.testPairDifferencePositionMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:00.229076+00:00
-- url     : https://prove2.me/submissions/d3098267-8841-45b4-936c-9c07f84e018b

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
theorem solution (p : HS3 × HS3) :
    testPairDifferencePositionMap p = (p.2 - p.1, p.1) := by 
  rfl

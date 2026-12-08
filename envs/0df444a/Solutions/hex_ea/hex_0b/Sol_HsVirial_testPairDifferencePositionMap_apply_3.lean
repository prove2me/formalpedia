-- Prove2me | solution 3 for HsVirial.testPairDifferencePositionMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:35:50.447049+00:00
-- url     : https://prove2.me/submissions/5e140a7b-24ff-4f2b-8390-cabab8beccec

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold testPairDifferencePositionMap; first | rfl | simp_all | ring | omega | grind | aesop)

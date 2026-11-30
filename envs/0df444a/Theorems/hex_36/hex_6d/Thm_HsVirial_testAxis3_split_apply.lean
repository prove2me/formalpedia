-- Prove2me | Theorems.hex_36.hex_6d.Thm_HsVirial_testAxis3_split_apply
-- name    : HsVirial.testAxis3_split_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:47:50.078821+00:00
-- url     : https://prove2.me/theorems/366d0456-e644-5b7a-9c83-1184deb0fcc0
-- title:
--   Hs Virial: test Axis3 split apply
-- statement:
--   The Hs Virial construction uses the test Axis3 split apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L323-L325
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L323-L325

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

theorem HsVirial.testAxis3_split_apply (s : ℝ) (y : HS2) :
    testSplit3 (testAxis3 s y) = (s, y) := by sorry

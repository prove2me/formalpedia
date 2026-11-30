-- Prove2me | Theorems.hex_40.hex_ea.Thm_HsVirial_testAxisIntersection_section_integral_eq_lens
-- name    : HsVirial.testAxisIntersection_section_integral_eq_lens
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:53.672468+00:00
-- url     : https://prove2.me/theorems/40ea83d3-11c4-53fd-85f6-34fd6e63c059
-- title:
--   Hs Virial: test Axis Intersection section integral eq lens
-- statement:
--   The Hs Virial construction uses the test Axis Intersection section integral eq lens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L262-L281
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L262-L281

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

theorem HsVirial.testAxisIntersection_section_integral_eq_lens (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t : ℝ, Real.pi * testSectionRadius s t ^ 2) =
      hardSphereLens s := by sorry

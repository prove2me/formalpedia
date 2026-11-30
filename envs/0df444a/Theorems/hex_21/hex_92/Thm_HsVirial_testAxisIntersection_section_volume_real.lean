-- Prove2me | Theorems.hex_21.hex_92.Thm_HsVirial_testAxisIntersection_section_volume_real
-- name    : HsVirial.testAxisIntersection_section_volume_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:55.959887+00:00
-- url     : https://prove2.me/theorems/2192a685-8c14-5c0a-adbc-904f5b98ab05
-- title:
--   Hs Virial: test Axis Intersection section volume real
-- statement:
--   The Hs Virial construction uses the test Axis Intersection section volume real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L398-L407
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L398-L407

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

theorem HsVirial.testAxisIntersection_section_volume_real (s t : ℝ) :
    (volume : Measure HS2).real (Prod.mk t ⁻¹' testAxisIntersection s) =
      Real.pi * testSectionRadius s t ^ 2 := by sorry

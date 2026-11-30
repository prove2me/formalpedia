-- Prove2me | Theorems.hex_2f.hex_71.Thm_HsVirial_testAxisIntersection_volume_as_lintegral
-- name    : HsVirial.testAxisIntersection_volume_as_lintegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:48:12.580126+00:00
-- url     : https://prove2.me/theorems/2f71e211-fe2c-5ce7-8c30-40d739c67cc6
-- title:
--   Hs Virial: test Axis Intersection volume as lintegral
-- statement:
--   The Hs Virial construction uses the test Axis Intersection volume as lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L381-L396
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L381-L396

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

theorem HsVirial.testAxisIntersection_volume_as_lintegral (s : ℝ) (hs : 0 ≤ s) :
    volume (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' testAxisIntersection s) := by sorry

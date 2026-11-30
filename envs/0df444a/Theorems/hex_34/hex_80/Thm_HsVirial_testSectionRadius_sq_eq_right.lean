-- Prove2me | Theorems.hex_34.hex_80.Thm_HsVirial_testSectionRadius_sq_eq_right
-- name    : HsVirial.testSectionRadius_sq_eq_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:34.629497+00:00
-- url     : https://prove2.me/theorems/34809ea9-ba5f-5a8d-b2b6-3502e9fb749c
-- title:
--   Hs Virial: test Section Radius sq eq right
-- statement:
--   The Hs Virial construction uses the test Section Radius sq eq right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L125-L146
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L125-L146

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

theorem HsVirial.testSectionRadius_sq_eq_right (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlo : s - 1 < t) (hmid : t ≤ s / 2) :
    testSectionRadius s t ^ 2 = 1 - (t - s) ^ 2 := by sorry

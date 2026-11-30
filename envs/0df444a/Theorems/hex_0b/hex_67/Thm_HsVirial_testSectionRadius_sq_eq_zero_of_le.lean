-- Prove2me | Theorems.hex_0b.hex_67.Thm_HsVirial_testSectionRadius_sq_eq_zero_of_le
-- name    : HsVirial.testSectionRadius_sq_eq_zero_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:36.568407+00:00
-- url     : https://prove2.me/theorems/0b6795e2-82ed-5835-94c7-946e3474bb7e
-- title:
--   Hs Virial: test Section Radius sq eq zero of le
-- statement:
--   The Hs Virial construction uses the test Section Radius sq eq zero of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L170-L177
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L170-L177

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

theorem HsVirial.testSectionRadius_sq_eq_zero_of_le (s t : ℝ) (h : t ≤ s - 1) :
    testSectionRadius s t ^ 2 = 0 := by sorry

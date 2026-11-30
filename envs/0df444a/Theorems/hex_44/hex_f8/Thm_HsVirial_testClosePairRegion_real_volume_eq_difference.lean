-- Prove2me | Theorems.hex_44.hex_f8.Thm_HsVirial_testClosePairRegion_real_volume_eq_difference
-- name    : HsVirial.testClosePairRegion_real_volume_eq_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:11.926759+00:00
-- url     : https://prove2.me/theorems/44f8856e-68eb-59f4-9647-5c09ddeec140
-- title:
--   Hs Virial: test Close Pair Region real volume eq difference
-- statement:
--   The Hs Virial construction uses the test Close Pair Region real volume eq difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L735-L751
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L735-L751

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

theorem HsVirial.testClosePairRegion_real_volume_eq_difference :
    (volume : Measure (HS3 × HS3)).real hardSphereClosePairRegion =
      (volume : Measure (HS3 × HS3)).real
        testClosePairDifferenceRegion := by sorry

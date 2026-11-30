-- Prove2me | Theorems.hex_3a.hex_5d.Thm_HsVirial_testPairDifferencePositionMap_preimage_close
-- name    : HsVirial.testPairDifferencePositionMap_preimage_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:10.597215+00:00
-- url     : https://prove2.me/theorems/3a5daa38-3b65-52dd-a67e-c4e63d6fe645
-- title:
--   Hs Virial: test Pair Difference Position Map preimage close
-- statement:
--   The Hs Virial construction uses the test Pair Difference Position Map preimage close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L639-L654
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L639-L654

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

theorem HsVirial.testPairDifferencePositionMap_preimage_close :
    testPairDifferencePositionMap ⁻¹' testClosePairDifferenceRegion =
      hardSphereClosePairRegion := by sorry

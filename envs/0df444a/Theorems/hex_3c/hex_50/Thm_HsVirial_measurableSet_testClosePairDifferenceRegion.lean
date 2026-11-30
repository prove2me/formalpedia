-- Prove2me | Theorems.hex_3c.hex_50.Thm_HsVirial_measurableSet_testClosePairDifferenceRegion
-- name    : HsVirial.measurableSet_testClosePairDifferenceRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:49.351867+00:00
-- url     : https://prove2.me/theorems/3c5095dd-114e-5991-acc5-7207b1e36714
-- title:
--   Hs Virial: measurable Set test Close Pair Difference Region
-- statement:
--   The Hs Virial construction uses the measurable Set test Close Pair Difference Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L616-L637
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L616-L637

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

theorem HsVirial.measurableSet_testClosePairDifferenceRegion :
    MeasurableSet testClosePairDifferenceRegion := by sorry

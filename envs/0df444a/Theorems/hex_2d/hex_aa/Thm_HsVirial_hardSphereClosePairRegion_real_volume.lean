-- Prove2me | Theorems.hex_2d.hex_aa.Thm_HsVirial_hardSphereClosePairRegion_real_volume
-- name    : HsVirial.hardSphereClosePairRegion_real_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:02.003374+00:00
-- url     : https://prove2.me/theorems/2daaa4c8-6baf-4f9f-9de5-2238a3c93590
-- title:
--   Hs Virial: hard Sphere Close Pair Region real volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Close Pair Region real volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L847-L851
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L847-L851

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

theorem HsVirial.hardSphereClosePairRegion_real_volume :
    (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereClosePairRegion =
      5 * Real.pi ^ 2 / 6 := by sorry

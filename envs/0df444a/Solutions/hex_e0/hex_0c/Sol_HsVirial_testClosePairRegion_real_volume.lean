-- Prove2me | solution 1 for HsVirial.testClosePairRegion_real_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:31.107128+00:00
-- url     : https://prove2.me/submissions/b7ad7c2e-99fd-4333-a19e-a2fc27971cfd

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_44.hex_f8.Thm_HsVirial_testClosePairRegion_real_volume_eq_difference
import Theorems.hex_ab.hex_20.Thm_HsVirial_testClosePairDifferenceRegion_radial_volume
import Theorems.hex_bd.hex_88.Thm_HsVirial_hardSphereKappa_eq
import Theorems.hex_7a.hex_1d.Thm_HsVirial_intervalIntegral_hardSphereLens_mul_sq


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (volume : Measure (HS3 × HS3)).real hardSphereClosePairRegion =
      5 * Real.pi ^ 2 / 6 := by
  calc
    (volume : Measure (HS3 × HS3)).real hardSphereClosePairRegion =
        (volume : Measure (HS3 × HS3)).real
          testClosePairDifferenceRegion :=
      testClosePairRegion_real_volume_eq_difference
    _ = 3 * hardSphereKappa *
        (∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2) :=
      testClosePairDifferenceRegion_radial_volume
    _ = 5 * Real.pi ^ 2 / 6 := by
      rw [intervalIntegral_hardSphereLens_mul_sq, hardSphereKappa_eq]
      ring
end HsVirial

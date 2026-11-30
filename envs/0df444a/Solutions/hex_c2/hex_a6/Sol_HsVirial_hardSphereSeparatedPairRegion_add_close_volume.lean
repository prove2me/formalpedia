-- Prove2me | solution 1 for HsVirial.hardSphereSeparatedPairRegion_add_close_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:40.091419+00:00
-- url     : https://prove2.me/submissions/7254efd5-706a-467d-9461-7a650c21c814

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_ad.hex_c9.Thm_HsVirial_measurableSet_hardSphereClosePairRegion
import Theorems.hex_78.hex_8a.Thm_HsVirial_hardSphereSeparatedPairRegion_eq_product_sdiff_close
import Theorems.hex_a7.hex_e9.Thm_HsVirial_hardSphereClosePairRegion_subset_product

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (volume : Measure (HSPosition 3 × HSPosition 3))
        hardSphereSeparatedPairRegion +
      volume hardSphereClosePairRegion =
      volume (ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1) := by
  rw [hardSphereSeparatedPairRegion_eq_product_sdiff_close]
  have h := measure_sdiff_add_inter
    (μ := (volume : Measure (HSPosition 3 × HSPosition 3)))
    (ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1)
    measurableSet_hardSphereClosePairRegion
  rw [inter_eq_right.mpr hardSphereClosePairRegion_subset_product] at h
  exact h
end HsVirial

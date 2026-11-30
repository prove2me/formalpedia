-- Prove2me | solution 1 for HsVirial.hardSphereSeparatedPairRegion_flatten_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:59.859715+00:00
-- url     : https://prove2.me/submissions/7dd255b1-1400-4897-b185-e5299dff737e

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_8e.hex_06.Thm_HsVirial_measurableSet_hardSphereSeparatedPairRegion
import Theorems.hex_a9.hex_94.Thm_HsVirial_measurePreserving_hardSpherePairCoordinateEquiv
import Theorems.hex_d3.hex_f2.Thm_HsVirial_measure_image_eq_of_measurePreserving


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (volume : Measure (Fin 2 × Fin 3 → ℝ)).real
        (hardSpherePairCoordinateEquiv '' hardSphereSeparatedPairRegion) =
      (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion := by
  exact congrArg ENNReal.toReal
    (measure_image_eq_of_measurePreserving hardSpherePairCoordinateEquiv
      measurePreserving_hardSpherePairCoordinateEquiv
      measurableSet_hardSphereSeparatedPairRegion)
end HsVirial

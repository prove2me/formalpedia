-- Prove2me | solution 1 for HsVirial.testMeasurePreserving_pairDifferencePositionMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:53.900156+00:00
-- url     : https://prove2.me/submissions/dac26a99-2045-4a3b-87c4-406b44d568b6

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_a9.hex_94.Thm_HsVirial_measurePreserving_hardSpherePairCoordinateEquiv
import Theorems.hex_30.hex_28.Thm_HsVirial_measurePreserving_hardSpherePairDifferenceLinearMap


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    MeasurePreserving testPairDifferencePositionMap
      (volume : Measure (HS3 × HS3)) (volume : Measure (HS3 × HS3)) := by
  let hcoord := measurePreserving_hardSpherePairCoordinateEquiv
  let hdiff := measurePreserving_hardSpherePairDifferenceLinearMap
  let hback : MeasurePreserving (hardSpherePairCoordinateEquiv.symm)
      (volume : Measure (Fin 2 × Fin 3 → ℝ))
      (volume : Measure (HS3 × HS3)) :=
    MeasurePreserving.symm hardSpherePairCoordinateEquiv hcoord
  have hswap : MeasurePreserving Prod.swap
      (volume : Measure (HS3 × HS3)) (volume : Measure (HS3 × HS3)) :=
    Measure.measurePreserving_swap
  change MeasurePreserving
    (Prod.swap ∘ (hardSpherePairCoordinateEquiv.symm ∘
      (hardSpherePairDifferenceLinearMap ∘ hardSpherePairCoordinateEquiv)))
      volume volume
  exact hswap.comp (hback.comp (hdiff.comp hcoord))
end HsVirial

-- Prove2me | solution 1 for HsVirial.hardSphereFlatProductBallRegion_measure_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:39.891267+00:00
-- url     : https://prove2.me/submissions/1b9fcd12-8704-4623-8910-a5f98dbb213f

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_f1.hex_2d.Thm_HsVirial_hardSphereFlatProductBallRegion_subset_closedBall

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (n : Nat) :
    (volume : Measure (Fin n × Fin 3 → ℝ))
        (hardSphereFlatProductBallRegion n) ≠ ∞ := by
  have hball : (volume : Measure (Fin n × Fin 3 → ℝ))
        (closedBall (0 : Fin n × Fin 3 → ℝ) 1) < ∞ :=
    (isCompact_closedBall (0 : Fin n × Fin 3 → ℝ) 1).measure_lt_top
  exact (lt_of_le_of_lt
    (measure_mono (hardSphereFlatProductBallRegion_subset_closedBall n)) hball).ne
end HsVirial

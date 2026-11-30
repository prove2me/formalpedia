-- Prove2me | solution 1 for HsVirial.hardSphereBlockBallRegion_eq_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:06.952285+00:00
-- url     : https://prove2.me/submissions/7e7b1a9c-7b57-4347-9995-1b56ad2b33f8

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (n : Nat) :
    hardSphereBlockBallRegion n =
      hardSphereBlockToPositionEquiv n ⁻¹'
        hardSphereProductBallRegion n := by
  ext x
  change (∀ i, (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (x i) ∈
      Metric.ball (0 : HSPosition 3) 1) ↔
    ∀ i, (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (x i) ∈
      Metric.ball (0 : HSPosition 3) 1
  rfl
end HsVirial

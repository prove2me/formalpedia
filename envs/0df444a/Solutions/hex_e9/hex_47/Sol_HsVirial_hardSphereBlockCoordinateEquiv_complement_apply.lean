-- Prove2me | solution 1 for HsVirial.hardSphereBlockCoordinateEquiv_complement_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:52:05.942245+00:00
-- url     : https://prove2.me/submissions/5d17dbfd-336e-4640-89c2-1a893bdbef8b

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    (m q : Nat) (x : Fin (m * 2 + q) → HSPosition 3) (i : Fin q) :
    (hardSphereBlockCoordinateEquiv m q x).2 i =
      x (Fin.natAdd (m * 2) i) := by
  rfl
end HsVirial

-- Prove2me | solution 1 for HsVirial.hardSphereBlockCoordinateEquiv_snd_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:52:05.184942+00:00
-- url     : https://prove2.me/submissions/7b2029f7-22ff-4d71-9407-b6ce7b097be5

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
    (m q : Nat) (x : Fin (m * 2 + q) → HSPosition 3) (i : Fin m) :
    ((hardSphereBlockCoordinateEquiv m q x).1 i).2 =
      x (Fin.castAdd q (@finProdFinEquiv m 2 (i, 1))) := by
  rfl
end HsVirial

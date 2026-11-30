-- Prove2me | solution 1 for HsVirial.hardSphereReindexedBlockCoordinateEquiv_fst_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:16.924746+00:00
-- url     : https://prove2.me/submissions/2a50677d-84c6-4912-ac95-e4e323b198e4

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
    {n m q : Nat} (e : Fin (m * 2 + q) ≃ Fin n)
    (x : Fin n → HSPosition 3) (i : Fin m) :
    ((hardSphereReindexedBlockCoordinateEquiv e x).1 i).1 =
      x (e (Fin.castAdd q (@finProdFinEquiv m 2 (i, 0)))) := by
  rfl
end HsVirial

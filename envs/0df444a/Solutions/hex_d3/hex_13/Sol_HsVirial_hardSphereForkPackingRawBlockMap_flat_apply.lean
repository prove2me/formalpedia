-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingRawBlockMap_flat_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:24.239057+00:00
-- url     : https://prove2.me/submissions/f5cf0877-a76b-440c-93db-bd5decfd4172

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_a1.hex_e6.Thm_HsVirial_hardSphereReindexedBlockCoordinateEquiv_symm_apply

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (r : HardSphereConfiguration k 3)
    (i : Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP)) :
    (hardSphereBlockCoordinateEquiv P.card
      (hardSphereForkPackingComplementCard hT hP)).symm
        (hardSphereForkPackingRawBlockMap hT hP r) i =
      hardSphereTreeDifferencePositionMap hT r
        (hardSphereForkPackingIndexEquiv hT hP i) := by
  change (hardSphereBlockCoordinateEquiv P.card
      (hardSphereForkPackingComplementCard hT hP)).symm
        (hardSphereReindexedBlockCoordinateEquiv (hardSphereForkPackingIndexEquiv hT hP)
          (hardSphereTreeDifferencePositionMap hT r)) i = _
  rw [hardSphereReindexedBlockCoordinateEquiv_symm_apply]
end HsVirial

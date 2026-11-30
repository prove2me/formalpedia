-- Prove2me | Theorems.hex_3b.hex_da.Thm_HsVirial_hardSphereForkPackingBlockMap_complement_apply
-- name    : HsVirial.hardSphereForkPackingBlockMap_complement_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:51:47.055493+00:00
-- url     : https://prove2.me/theorems/3bda0ec1-dbca-5009-90a4-8ef5731f6dbe
-- title:
--   Hs Virial: hard Sphere Fork Packing Block Map complement apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Block Map complement apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L717-L734
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L717-L734

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingBlockMap_complement_apply {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (r : HardSphereConfiguration k 3)
    (i : Fin (hardSphereForkPackingComplementCard hT hP)) :
    (hardSphereForkPackingBlockMap hT hP r).2 i =
      hardSphereTreeDifferencePositionMap hT r
        (hardSphereForkPackingIndexEquiv hT hP
          (Fin.natAdd (P.card * 2) i)) := by sorry

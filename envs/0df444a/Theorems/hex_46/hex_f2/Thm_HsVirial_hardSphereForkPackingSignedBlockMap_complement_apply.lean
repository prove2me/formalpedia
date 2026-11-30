-- Prove2me | Theorems.hex_46.hex_f2.Thm_HsVirial_hardSphereForkPackingSignedBlockMap_complement_apply
-- name    : HsVirial.hardSphereForkPackingSignedBlockMap_complement_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:49.387152+00:00
-- url     : https://prove2.me/theorems/46f21c39-7695-5a93-b3a3-2b317d00a9ee
-- title:
--   Hs Virial: hard Sphere Fork Packing Signed Block Map complement apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Signed Block Map complement apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L643-L664
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L643-L664

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingSignedBlockMap_complement_apply {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (z : (Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3))
    (i : Fin (hardSphereForkPackingComplementCard hT hP)) :
    (hardSphereForkPackingSignedBlockMap hT hP z).2 i =
      hardSphereApplyReversal
        (hardSphereForkPackingFlatReversed hT hP
          (Fin.natAdd (P.card * 2) i))
        ((hardSphereBlockCoordinateEquiv P.card
          (hardSphereForkPackingComplementCard hT hP)).symm z
          (Fin.natAdd (P.card * 2) i)) := by sorry

-- Prove2me | Theorems.hex_00.hex_b1.Thm_HsVirial_measurePreserving_hardSphereForkPackingRawBlockMap
-- name    : HsVirial.measurePreserving_hardSphereForkPackingRawBlockMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:26.095874+00:00
-- url     : https://prove2.me/theorems/00b1e9cf-2e8c-52ec-b4f3-b40005b2b3a5
-- title:
--   Hs Virial: measure Preserving hard Sphere Fork Packing Raw Block Map
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Fork Packing Raw Block Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L440-L455
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L440-L455

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurePreserving_hardSphereForkPackingRawBlockMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    MeasurePreserving (hardSphereForkPackingRawBlockMap hT hP)
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure ((Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3))) := by sorry

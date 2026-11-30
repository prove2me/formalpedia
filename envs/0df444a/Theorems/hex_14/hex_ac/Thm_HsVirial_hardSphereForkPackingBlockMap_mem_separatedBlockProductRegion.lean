-- Prove2me | Theorems.hex_14.hex_ac.Thm_HsVirial_hardSphereForkPackingBlockMap_mem_separatedBlockProductRegion
-- name    : HsVirial.hardSphereForkPackingBlockMap_mem_separatedBlockProductRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:51:50.064694+00:00
-- url     : https://prove2.me/theorems/14acb296-fe59-5bdf-9ef0-441ee206086c
-- title:
--   Hs Virial: hard Sphere Fork Packing Block Map mem separated Block Product Region
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Block Map mem separated Block Product Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L736-L767
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L736-L767

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingBlockMap_mem_separatedBlockProductRegion {k : Nat}
    [NeZero k] {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    {r : HardSphereConfiguration k 3}
    (hr : r ∈ hardSphereTreeRegion T)
    (hrAvoid : r ∈ hardSphereForkAvoidanceRegion T P) :
    hardSphereForkPackingBlockMap hT hP r ∈
      hardSphereSeparatedBlockProductRegion P.card
        (hardSphereForkPackingComplementCard hT hP) := by sorry

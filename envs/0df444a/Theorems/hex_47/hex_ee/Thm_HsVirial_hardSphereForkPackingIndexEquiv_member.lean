-- Prove2me | Theorems.hex_47.hex_ee.Thm_HsVirial_hardSphereForkPackingIndexEquiv_member
-- name    : HsVirial.hardSphereForkPackingIndexEquiv_member
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:49:10.280236+00:00
-- url     : https://prove2.me/theorems/47eee3ff-efdf-53de-8916-45b36bda5789
-- title:
--   Hs Virial: hard Sphere Fork Packing Index Equiv member
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Index Equiv member property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L372-L396
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L372-L396

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingIndexEquiv_member {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (i : Fin P.card) (j : Fin 2) :
    hardSphereForkPackingIndexEquiv hT hP
        (Fin.castAdd (hardSphereForkPackingComplementCard hT hP)
          (@finProdFinEquiv P.card 2 (i, j))) =
    hardSphereForkPackingMemberIndexFin hT hP (i, j) := by sorry

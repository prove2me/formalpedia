-- Prove2me | Theorems.hex_2e.hex_55.Thm_HsVirial_hardSphereForkPackingSelectedIndices_card
-- name    : HsVirial.hardSphereForkPackingSelectedIndices_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:06.567255+00:00
-- url     : https://prove2.me/theorems/2e553c77-9861-5e0b-8999-95a4ac71fa8d
-- title:
--   Hs Virial: hard Sphere Fork Packing Selected Indices card
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Selected Indices card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L300-L309
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L300-L309

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingSelectedIndices_card {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P) :
    (hardSphereForkPackingSelectedIndices hT hP).card = P.card * 2 := by sorry

-- Prove2me | Theorems.hex_2c.hex_c7.Thm_HsVirial_hardSphereForkPackingComplementCard_eq
-- name    : HsVirial.hardSphereForkPackingComplementCard_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:10.285761+00:00
-- url     : https://prove2.me/theorems/2cc73a9b-2f79-5b01-958c-ede12dab0bc4
-- title:
--   Hs Virial: hard Sphere Fork Packing Complement Card eq
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Complement Card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L337-L350
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L337-L350

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingComplementCard_eq {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P) :
    hardSphereForkPackingComplementCard hT hP =
      (k - 1) - P.card * 2 := by sorry

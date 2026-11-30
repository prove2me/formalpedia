-- Prove2me | Theorems.hex_0c.hex_0b.Thm_HsVirial_hardSphereForkPacking_two_mul_card_le_pred
-- name    : HsVirial.hardSphereForkPacking_two_mul_card_le_pred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:18.118148+00:00
-- url     : https://prove2.me/theorems/0c0b5c46-f63b-5801-9375-7b6b2c0dd040
-- title:
--   Hs Virial: hard Sphere Fork Packing two mul card le pred
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing two mul card le pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L72-L79
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L72-L79

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPacking_two_mul_card_le_pred {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    2 * P.card ≤ k - 1 := by sorry

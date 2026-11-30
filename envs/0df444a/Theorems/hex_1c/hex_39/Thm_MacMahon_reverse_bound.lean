-- Prove2me | Theorems.hex_1c.hex_39.Thm_MacMahon_reverse_bound
-- name    : MacMahon.reverse_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:06:36.324125+00:00
-- url     : https://prove2.me/theorems/1c3976df-17ed-4bea-aca4-0f661c7e865b
-- title:
--   Mac Mahon: reverse bound
-- statement:
--   The Mac Mahon construction uses the reverse bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L83-L90
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L83-L90

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.reverse_bound (a : Inventory) (hz : DiagonalZero a) (h : Universal a)
    (ht : total a = 12) : ∀ i j, a (j,i) ≤ 2*a (i,j) := by sorry

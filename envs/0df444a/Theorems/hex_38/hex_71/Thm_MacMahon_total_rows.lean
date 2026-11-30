-- Prove2me | Theorems.hex_38.hex_71.Thm_MacMahon_total_rows
-- name    : MacMahon.total_rows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:58:06.964302+00:00
-- url     : https://prove2.me/theorems/387107e8-a7c4-517a-b723-4487f3c430c2
-- title:
--   Mac Mahon: total rows
-- statement:
--   The Mac Mahon construction uses the total rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L27-L28
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L27-L28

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

theorem MacMahon.total_rows (a : Inventory) : total a = ∑ i, row a i := by sorry

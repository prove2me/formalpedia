-- Prove2me | Theorems.hex_00.hex_e2.Thm_MacMahon_minimum_has_no_repeats
-- name    : MacMahon.minimum_has_no_repeats
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:51:39.02855+00:00
-- url     : https://prove2.me/theorems/00e270c3-646a-52ff-a795-8acc9abbbf61
-- title:
--   Mac Mahon: minimum has no repeats
-- statement:
--   The Mac Mahon construction uses the minimum has no repeats property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Theorems.lean#L24-L27
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Theorems.lean#L24-L27

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
set_option autoImplicit true
@[expose] public section
public section
open MacMahon

theorem MacMahon.minimum_has_no_repeats (a : Inventory) (hz : DiagonalZero a)
    (ht : total a = 12) (h : Universal a) : ∀ p, a p ≤ 1 := by sorry

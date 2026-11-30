-- Prove2me | Theorems.hex_3b.hex_c4.Thm_MacMahon_exactly_ten
-- name    : MacMahon.exactly_ten
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:52:03.256192+00:00
-- url     : https://prove2.me/theorems/3bc4e111-25a0-5fad-a529-4e3e46ee61d9
-- title:
--   Mac Mahon: exactly ten
-- statement:
--   Exactly ten labelled minimum universal inventories exist.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Theorems.lean#L43-L45
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Theorems.lean#L43-L45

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

theorem MacMahon.exactly_ten : Nat.card MinimumInventory = 10 := by sorry

-- Prove2me | Theorems.hex_01.hex_0b.Thm_MacMahon_all_colourings
-- name    : MacMahon.all_colourings
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:44:52.468036+00:00
-- url     : https://prove2.me/theorems/010bcd76-dba9-5794-b14a-23642ae848d0
-- title:
--   Mac Mahon: all colourings
-- statement:
--   Every six-colour face assignment has a unique labelled variety and rotation.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Colourings.lean#L53-L56
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Colourings.lean#L53-L56

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
set_option autoImplicit true
@[expose] public section
public section
open MacMahon

theorem MacMahon.all_colourings : Function.Bijective orientedColouring := by sorry

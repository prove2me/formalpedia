-- Prove2me | Theorems.hex_30.hex_42.Thm_MacMahon_rotations_distinct
-- name    : MacMahon.rotations_distinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:53:16.099936+00:00
-- url     : https://prove2.me/theorems/3042029d-2509-5332-b18b-f4396a6c243c
-- title:
--   Mac Mahon: rotations distinct
-- statement:
--   The Mac Mahon construction uses the rotations distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L50-L50
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L50-L50

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.rotations_distinct : Function.Injective rotations := by sorry

-- Prove2me | Theorems.hex_39.hex_2b.Thm_MacMahon_rotation_table_complete
-- name    : MacMahon.rotation_table_complete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:52:03.736673+00:00
-- url     : https://prove2.me/theorems/392b0f13-e7e6-5a01-b8cd-76e855e1810f
-- title:
--   Mac Mahon: rotation table complete
-- statement:
--   The Mac Mahon construction uses the rotation table complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L36-L37
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L36-L37

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.rotation_table_complete : ∀ a b c : Fin 6, ValidAxes a b c →
    ∃ n : Fin 24, fromAxes a b c = rotations n := by sorry

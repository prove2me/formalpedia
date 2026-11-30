-- Prove2me | Theorems.hex_40.hex_52.Thm_MacMahon_rotation_inverse
-- name    : MacMahon.rotation_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:10:16.506659+00:00
-- url     : https://prove2.me/theorems/40522c8b-d361-5526-a7e6-984a7c206b5d
-- title:
--   Mac Mahon: rotation inverse
-- statement:
--   The Mac Mahon construction uses the rotation inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L61-L62
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L61-L62

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.rotation_inverse : ∀ r : Fin 24, ∃ s : Fin 24,
    ∀ f : Fin 6, rotations r (rotations s f) = f := by sorry

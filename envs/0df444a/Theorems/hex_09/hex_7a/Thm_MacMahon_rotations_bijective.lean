-- Prove2me | Theorems.hex_09.hex_7a.Thm_MacMahon_rotations_bijective
-- name    : MacMahon.rotations_bijective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:53:15.446668+00:00
-- url     : https://prove2.me/theorems/097a54d1-7e01-5eea-bbe8-d70ddcd258f1
-- title:
--   Mac Mahon: rotations bijective
-- statement:
--   The Mac Mahon construction uses the rotations bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L47-L48
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L47-L48

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.rotations_bijective : ∀ n : Fin 24, Function.Bijective (rotations n) := by sorry

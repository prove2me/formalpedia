-- Prove2me | Theorems.hex_30.hex_af.Thm_MacMahon_triple_card
-- name    : MacMahon.triple_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:38:52.85789+00:00
-- url     : https://prove2.me/theorems/30afa1c6-4c9f-5425-b48b-ea5dfb2e85e6
-- title:
--   Mac Mahon: triple card
-- statement:
--   The Mac Mahon construction uses the triple card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L22-L22
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L22-L22

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.triple_card : ∀ b : Fin 10, (triple b).card = 3 := by sorry

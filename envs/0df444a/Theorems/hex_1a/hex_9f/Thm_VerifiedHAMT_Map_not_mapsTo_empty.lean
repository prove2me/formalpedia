-- Prove2me | Theorems.hex_1a.hex_9f.Thm_VerifiedHAMT_Map_not_mapsTo_empty
-- name    : VerifiedHAMT.Map.not_mapsTo_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T08:01:54.291164+00:00
-- url     : https://prove2.me/theorems/1a9fe129-54f7-4bcd-988d-148cf20a7fc2
-- title:
--   Map: not maps To empty
-- statement:
--   The Map construction uses the not maps To empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/verse-lab/VerifiedHAMT/blob/244601f8deb02c0d6d8f855bebc4bbe368ad0c98/VerifiedHAMT/Map.lean#L176-L178
-- source:
--   https://github.com/verse-lab/VerifiedHAMT/blob/244601f8deb02c0d6d8f855bebc4bbe368ad0c98/VerifiedHAMT/Map.lean#L176-L178

module
public import Definitions.hex_d5.hex_9f.Def_VerifiedHAMT_InsertProofs
public import Definitions.hex_07.hex_f5.Def_VerifiedHAMT_ContainsThenInsert
public import Definitions.hex_bf.hex_53.Def_VerifiedHAMT_Find
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Batteries.Tactic.Alias
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Map
variable {α : Type u} {β : Type v} [BEq α] [Hashable α]

theorem VerifiedHAMT.Map.not_mapsTo_empty (key : α) (value : β) :
    ¬ (∅ : Map α β).MapsTo key value := by sorry

-- Prove2me | Theorems.hex_23.hex_7a.Thm_VerifiedHAMT_Map_contains_empty
-- name    : VerifiedHAMT.Map.contains_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T07:53:12.54371+00:00
-- url     : https://prove2.me/theorems/237a7318-c387-40a4-9013-54a3da50965e
-- title:
--   Map: contains empty
-- statement:
--   The Map construction uses the contains empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/verse-lab/VerifiedHAMT/blob/244601f8deb02c0d6d8f855bebc4bbe368ad0c98/VerifiedHAMT/Map.lean#L180-L181
-- source:
--   https://github.com/verse-lab/VerifiedHAMT/blob/244601f8deb02c0d6d8f855bebc4bbe368ad0c98/VerifiedHAMT/Map.lean#L180-L181

module
public import Definitions.hex_d5.hex_9f.Def_VerifiedHAMT_InsertProofs
public import Definitions.hex_07.hex_f5.Def_VerifiedHAMT_ContainsThenInsert
public import Definitions.hex_bf.hex_53.Def_VerifiedHAMT_Find
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Batteries.Tactic.Alias
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
public import Theorems.hex_df.hex_56.Thm_VerifiedHAMT_contains_empty

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Map
variable {α : Type u} {β : Type v} [BEq α] [Hashable α]

theorem VerifiedHAMT.Map.contains_empty [LawfulBEq α] (key : α) :
    (∅ : Map α β).contains key = false := by sorry

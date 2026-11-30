-- Prove2me | Theorems.hex_12.hex_d0.Thm_VerifiedHAMT_Set_mem_singleton
-- name    : VerifiedHAMT.Set.mem_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T07:57:51.738809+00:00
-- url     : https://prove2.me/theorems/12d01f5a-b4b4-4c97-946b-27093ec1f217
-- title:
--   Set: mem singleton
-- statement:
--   The Set construction uses the mem singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/verse-lab/VerifiedHAMT/blob/244601f8deb02c0d6d8f855bebc4bbe368ad0c98/VerifiedHAMT/Set.lean#L134-L137
-- source:
--   https://github.com/verse-lab/VerifiedHAMT/blob/244601f8deb02c0d6d8f855bebc4bbe368ad0c98/VerifiedHAMT/Set.lean#L134-L137

module
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
public import Lean.Data.PersistentHashSet
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Lean.Data.PersistentHashSet
import all Lean.Data.PersistentHashSet
public import Definitions.hex_ba.hex_f8.Def_VerifiedHAMT_Set
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Set
variable {α : Type u} [BEq α] [Hashable α]

theorem VerifiedHAMT.Set.mem_singleton [LawfulBEq α] (key q : α) :
    q ∈ ({key} : Set α) ↔ q = key := by sorry

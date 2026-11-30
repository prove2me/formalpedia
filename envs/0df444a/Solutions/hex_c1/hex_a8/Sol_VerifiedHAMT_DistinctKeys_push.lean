-- Prove2me | solution 1 for VerifiedHAMT.DistinctKeys.push
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T07:28:16.830334+00:00
-- url     : https://prove2.me/submissions/97cf2fe6-7ca0-45f9-9b7c-136e24cb435f

module
public import Lean.Data.PersistentHashMap
public import Std
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Definitions.hex_69.hex_06.Def_VerifiedHAMT_Basic
public import Theorems.hex_9b.hex_52.Thm_VerifiedHAMT_hasKey_collision
public import Theorems.hex_86.hex_f7.Thm_VerifiedHAMT_hasKey_mkCollisionNode
public import Theorems.hex_a8.hex_da.Thm_VerifiedHAMT_slot_zero
public import Theorems.hex_1d.hex_fe.Thm_VerifiedHAMT_valid_empty
public import Theorems.hex_17.hex_61.Thm_VerifiedHAMT_not_mem_empty
public import Theorems.hex_1e.hex_1d.Thm_VerifiedHAMT_hasBinding_collision
public import Theorems.hex_23.hex_06.Thm_VerifiedHAMT_hasBinding_mkCollisionNode
attribute [local simp] VerifiedHAMT.hasKey_collision
attribute [local simp] VerifiedHAMT.hasKey_mkCollisionNode
attribute [local simp] VerifiedHAMT.slot_zero
attribute [local simp] VerifiedHAMT.valid_empty
attribute [local simp] VerifiedHAMT.not_mem_empty
attribute [local simp] VerifiedHAMT.hasBinding_collision
attribute [local simp] VerifiedHAMT.hasBinding_mkCollisionNode

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open Lean.PersistentHashMap
variable {α : Type u} {β : Type v}
namespace VerifiedHAMT
namespace DistinctKeys
theorem _root_.solution {keys : Array α} (hu : DistinctKeys keys)
    {key : α} (fresh : key ∉ keys) : DistinctKeys (keys.push key) := by
  intro i hi j hj he ; simp [DistinctKeys] at hu ; grind
end DistinctKeys
end VerifiedHAMT

-- Prove2me | solution 1 for VerifiedHAMT.Set.mem_foldl_insert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T08:03:00.937405+00:00
-- url     : https://prove2.me/submissions/5f1bb580-a0f3-4457-b32e-f90dccd0c58a

module
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
public import Lean.Data.PersistentHashSet
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Lean.Data.PersistentHashSet
import all Lean.Data.PersistentHashSet
public import Definitions.hex_ba.hex_f8.Def_VerifiedHAMT_Set
public import Theorems.hex_6c.hex_2f.Thm_VerifiedHAMT_Set_toMap_ofMap
public import Theorems.hex_0c.hex_84.Thm_VerifiedHAMT_Set_ofMap_toMap
public import Theorems.hex_a2.hex_b0.Thm_VerifiedHAMT_Set_toRaw_ofRaw
public import Theorems.hex_a3.hex_97.Thm_VerifiedHAMT_Set_ofRaw_toRaw
public import Theorems.hex_ed.hex_a1.Thm_VerifiedHAMT_Set_empty_eq_emptyc
public import Theorems.hex_eb.hex_9e.Thm_VerifiedHAMT_Set_toRaw_empty
public import Theorems.hex_4e.hex_93.Thm_VerifiedHAMT_Set_toMap_insert
public import Theorems.hex_56.hex_3e.Thm_VerifiedHAMT_Set_toRaw_insert
public import Theorems.hex_7c.hex_44.Thm_VerifiedHAMT_Set_not_mem_empty
public import Theorems.hex_58.hex_6c.Thm_VerifiedHAMT_Set_size_empty
public import Theorems.hex_dd.hex_c3.Thm_VerifiedHAMT_Set_contains_empty
public import Theorems.hex_18.hex_87.Thm_VerifiedHAMT_Set_contains_insert
public import Theorems.hex_3a.hex_66.Thm_VerifiedHAMT_Set_contains_insert_self
public import Theorems.hex_a7.hex_88.Thm_VerifiedHAMT_Set_mem_insert_iff
public import Theorems.hex_2b.hex_5e.Thm_VerifiedHAMT_Set_mem_insert_self
public import Theorems.hex_12.hex_d0.Thm_VerifiedHAMT_Set_mem_singleton
public import Theorems.hex_23.hex_7a.Thm_VerifiedHAMT_Map_contains_empty
public import Theorems.hex_92.hex_23.Thm_VerifiedHAMT_Map_contains_insert
public import Theorems.hex_8c.hex_89.Thm_VerifiedHAMT_Map_contains_insert_self
public import Theorems.hex_98.hex_74.Thm_VerifiedHAMT_Map_mem_insert_iff
public import Theorems.hex_cf.hex_1e.Thm_VerifiedHAMT_Map_not_mem_empty
public import Theorems.hex_8e.hex_59.Thm_VerifiedHAMT_Map_ofRaw_toRaw
public import Theorems.hex_5b.hex_32.Thm_VerifiedHAMT_Map_size_empty
public import Theorems.hex_bd.hex_6b.Thm_VerifiedHAMT_Map_toRaw_empty
public import Theorems.hex_59.hex_3c.Thm_VerifiedHAMT_Map_toRaw_insert
public import Theorems.hex_19.hex_41.Thm_VerifiedHAMT_Map_toRaw_ofRaw
public import Theorems.hex_df.hex_56.Thm_VerifiedHAMT_contains_empty
public import Theorems.hex_ae.hex_94.Thm_VerifiedHAMT_contains_insert
public import Theorems.hex_e5.hex_2e.Thm_VerifiedHAMT_contains_insert_self
public import Theorems.hex_2f.hex_f9.Thm_VerifiedHAMT_mem_insert_iff
public import Theorems.hex_17.hex_61.Thm_VerifiedHAMT_not_mem_empty

attribute [local simp] VerifiedHAMT.Set.toMap_ofMap
attribute [local simp] VerifiedHAMT.Set.ofMap_toMap
attribute [local simp] VerifiedHAMT.Set.toRaw_ofRaw
attribute [local simp] VerifiedHAMT.Set.ofRaw_toRaw
attribute [local simp] VerifiedHAMT.Set.empty_eq_emptyc
attribute [local simp] VerifiedHAMT.Set.toRaw_empty
attribute [local simp] VerifiedHAMT.Set.toMap_insert
attribute [local simp] VerifiedHAMT.Set.toRaw_insert
attribute [local simp] VerifiedHAMT.Set.not_mem_empty
attribute [local simp] VerifiedHAMT.Set.size_empty
attribute [local simp] VerifiedHAMT.Set.contains_empty
attribute [local simp] VerifiedHAMT.Set.contains_insert
attribute [local simp] VerifiedHAMT.Set.contains_insert_self
attribute [local simp] VerifiedHAMT.Set.mem_insert_iff
attribute [local simp] VerifiedHAMT.Set.mem_insert_self
attribute [local simp] VerifiedHAMT.Set.mem_singleton

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Set
variable {α : Type u} [BEq α] [Hashable α]
namespace VerifiedHAMT.Set
theorem _root_.solution [LawfulBEq α] (keys : List α) (set : Set α) (q : α) :
    q ∈ keys.foldl insert set ↔ q ∈ set ∨ q ∈ keys := by
  induction keys generalizing set with
  | nil => simp
  | cons key keys ih =>
    simp only [List.foldl_cons, ih, mem_insert_iff, List.mem_cons]
    simp only [or_assoc, or_left_comm]
end VerifiedHAMT.Set

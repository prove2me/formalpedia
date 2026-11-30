-- Prove2me | solution 1 for UlmsTheorem.pHeight_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:54:45.860955+00:00
-- url     : https://prove2.me/submissions/818cb38c-3cea-45a8-b8eb-b1dca048ba90

module
public import Mathlib.Data.ENat.Lattice
public import Definitions.hex_e5.hex_0a.Def_LeanPool_UlmsTheorem_PGroups_UlmSubgroups
public import Mathlib.Algebra.Module.NatInt
public import Definitions.hex_12.hex_4b.Def_LeanPool_UlmsTheorem_PGroups_Heights
public import Theorems.hex_f8.hex_67.Thm_UlmsTheorem_mem_pImage
public import Theorems.hex_5b.hex_90.Thm_UlmsTheorem_mem_ulmSubgroup_add_one_iff
public import Theorems.hex_45.hex_65.Thm_UlmsTheorem_ulmSubgroup_zero
attribute [local simp] UlmsTheorem.mem_pImage
attribute [local simp] UlmsTheorem.mem_ulmSubgroup_add_one_iff
attribute [local simp] UlmsTheorem.ulmSubgroup_zero



set_option autoImplicit true
@[expose] public section
public section
open UlmsTheorem
variable (p : ℕ)
variable {G : Type*} [AddCommGroup G]
namespace UlmsTheorem
theorem _root_.solution : pHeight p (0 : G) = ⊤ := by
  simp only [pHeight, ite_true]
end UlmsTheorem

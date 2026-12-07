-- Prove2me | solution 2 for UlmsTheorem.mem_pImage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:47.034303+00:00
-- url     : https://prove2.me/submissions/89d6e58d-67ea-4ff7-8f12-9a34c27360b0

module
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Module.NatInt
public import Definitions.hex_f6.hex_fb.Def_LeanPool_UlmsTheorem_PGroups_Subgroups
set_option autoImplicit true
@[expose] public section
public section
open UlmsTheorem
variable (p : ℕ)
variable {G : Type*} [AddCommGroup G]
theorem solution (H : AddSubgroup G) (x : G) :
    x ∈ pImage p H ↔ ∃ y ∈ H, p • y = x := by 
  exact Iff.rfl

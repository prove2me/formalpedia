-- Prove2me | solution 1 for MarshallHall.leftCoset_mk_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:09.070414+00:00
-- url     : https://prove2.me/submissions/a39643d3-0abb-4ba8-922e-fa183781fc61

import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Equiv.Fintype
import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Group G]
namespace MarshallHall
theorem _root_.solution (H : Subgroup G) (x : G) :
    (Quotient.mk'' x : LeftCosetQuotient H) = Quotient.mk'' (1 : G) ↔ x ∈ H := by
  constructor
  · intro h
    have hrel := Quotient.exact' h
    rw [QuotientGroup.leftRel_apply] at hrel
    have hxinv : x⁻¹ ∈ H := by simpa using hrel
    simpa using H.inv_mem hxinv
  · intro hx
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    simpa using H.inv_mem hx
end MarshallHall

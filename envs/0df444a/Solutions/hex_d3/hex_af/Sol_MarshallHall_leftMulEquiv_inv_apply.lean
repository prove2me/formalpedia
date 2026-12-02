-- Prove2me | solution 1 for MarshallHall.leftMulEquiv_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:10.294736+00:00
-- url     : https://prove2.me/submissions/c2a10fb4-2393-4d07-9d71-747eb54bae3a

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
theorem _root_.solution (H : Subgroup G) (a : G)
    (x : LeftCosetQuotient H) :
    leftMulEquiv H a⁻¹ (leftMulEquiv H a x) = x := by
  have h := (leftMulEquiv H a).symm_apply_apply x
  simpa [leftMulEquiv] using h
end MarshallHall

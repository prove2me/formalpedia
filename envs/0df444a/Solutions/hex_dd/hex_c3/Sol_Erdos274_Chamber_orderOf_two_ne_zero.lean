-- Prove2me | solution 1 for Erdos274.Chamber.orderOf_two_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:22.777402+00:00
-- url     : https://prove2.me/submissions/0ce74035-ae8a-4503-8b43-44971ec3d5bb

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Theorems.hex_46.hex_df.Thm_Erdos274_SevenInstance_orderOf_two


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.Chamber
theorem _root_.solution : orderOf (2 : ZMod 7) ≠ 0 := by
  rw [SevenInstance.orderOf_two]
  norm_num
end Erdos274.Chamber

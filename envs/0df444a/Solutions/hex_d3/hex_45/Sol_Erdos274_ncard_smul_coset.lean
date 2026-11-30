-- Prove2me | solution 1 for Erdos274.ncard_smul_coset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:09.595802+00:00
-- url     : https://prove2.me/submissions/25a71205-c4a6-4a40-a51f-1f331421faab

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]
namespace Erdos274
theorem _root_.solution (x : G) (H : Subgroup G) :
    (x • (H : Set G)).ncard = Nat.card H := by
  rw [Set.ncard_smul_set, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
end Erdos274

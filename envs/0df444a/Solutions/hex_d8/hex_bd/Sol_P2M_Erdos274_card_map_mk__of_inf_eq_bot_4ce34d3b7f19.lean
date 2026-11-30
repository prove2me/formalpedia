-- Prove2me | solution 1 for P2M_Erdos274_card_map_mk__of_inf_eq_bot_4ce34d3b7f19
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:08.004741+00:00
-- url     : https://prove2.me/submissions/d9cbe457-afdb-41ed-97cd-fa5555c029ce

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Theorems.hex_6d.hex_9b.Thm_Erdos274_card_inf_mul_card_map

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]
namespace Erdos274
theorem _root_.solution {L P : Subgroup G} [P.Normal] (h : L ⊓ P = ⊥) :
    Nat.card (L.map (QuotientGroup.mk' P)) = Nat.card L := by
  have h1 := card_inf_mul_card_map L P
  rw [h] at h1
  simpa using h1
end Erdos274

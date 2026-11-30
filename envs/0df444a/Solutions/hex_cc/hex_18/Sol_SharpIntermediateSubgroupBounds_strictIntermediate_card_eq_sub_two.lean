-- Prove2me | solution 1 for SharpIntermediateSubgroupBounds.strictIntermediate_card_eq_sub_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:03:40.749288+00:00
-- url     : https://prove2.me/submissions/a70eefa6-6641-417c-9c91-0093baf926cd

import Definitions.hex_1c.hex_38.Def_SharpIntermediateSubgroupBounds_Escape
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring
import Definitions.hex_f0.hex_c3.Def_SharpIntermediateSubgroupBounds_Packing
import Theorems.hex_a4.hex_21.Thm_SharpIntermediateSubgroupBounds_strictIntermediate_card_add_two

set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open scoped BigOperators
noncomputable section
universe u
variable {G : Type u} [Group G] [Fintype G]
attribute [local instance] SharpIntermediateSubgroupBounds.packingSubgroupDecidableEq
attribute [local instance] SharpIntermediateSubgroupBounds.subgroupFinite
namespace SharpIntermediateSubgroupBounds
theorem _root_.solution (H : Subgroup G) (hHt : H < ⊤) :
    Nat.card (strictIntermediate H) = Nat.card (interval H) - 2 := by
  have h := strictIntermediate_card_add_two H hHt
  omega
end SharpIntermediateSubgroupBounds

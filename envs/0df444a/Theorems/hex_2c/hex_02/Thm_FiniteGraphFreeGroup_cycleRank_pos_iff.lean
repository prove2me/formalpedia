-- Prove2me | Theorems.hex_2c.hex_02.Thm_FiniteGraphFreeGroup_cycleRank_pos_iff
-- name    : FiniteGraphFreeGroup.cycleRank_pos_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:02:25.539781+00:00
-- url     : https://prove2.me/theorems/2c0233f5-ae70-52d0-afdb-b9eee905e030
-- title:
--   Finite Graph Free Group: cycle Rank pos iff
-- statement:
--   The Finite Graph Free Group construction uses the cycle Rank pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Consequences.lean#L128-L134
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Consequences.lean#L128-L134

import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.cycleRank_pos_iff {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    0 < cycleRank (V := V) ↔
      vertexCount (V := V) - 1 < edgeCount (V := V) := by sorry

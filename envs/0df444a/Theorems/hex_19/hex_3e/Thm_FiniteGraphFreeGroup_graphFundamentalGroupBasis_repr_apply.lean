-- Prove2me | Theorems.hex_19.hex_3e.Thm_FiniteGraphFreeGroup_graphFundamentalGroupBasis_repr_apply
-- name    : FiniteGraphFreeGroup.graphFundamentalGroupBasis_repr_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:02:17.498147+00:00
-- url     : https://prove2.me/theorems/193e6ddc-24e4-5af0-bbfb-110f1ba47a27
-- title:
--   Finite Graph Free Group: graph Fundamental Group Basis repr apply
-- statement:
--   The Finite Graph Free Group construction uses the graph Fundamental Group Basis repr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Consequences.lean#L52-L57
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Consequences.lean#L52-L57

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

theorem FiniteGraphFreeGroup.graphFundamentalGroupBasis_repr_apply {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V)
    (e : graphGeneratorSet root) :
    (graphFundamentalGroupBasis root).repr ((graphFundamentalGroupBasis root) e) =
      FreeGroup.of e := by sorry

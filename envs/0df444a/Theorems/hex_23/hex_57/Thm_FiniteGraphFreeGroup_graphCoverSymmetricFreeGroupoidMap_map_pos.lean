-- Prove2me | Theorems.hex_23.hex_57.Thm_FiniteGraphFreeGroup_graphCoverSymmetricFreeGroupoidMap_map_pos
-- name    : FiniteGraphFreeGroup.graphCoverSymmetricFreeGroupoidMap_map_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:06:47.848121+00:00
-- url     : https://prove2.me/theorems/2357c80c-4725-5d8d-a23a-e2222ff9d209
-- title:
--   Finite Graph Free Group: graph Cover Symmetric Free Groupoid Map map pos
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Symmetric Free Groupoid Map map pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L309-L314
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L309-L314

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.graphCoverSymmetricFreeGroupoidMap_map_pos
    {V : Type u} [Quiver.{u} V] (root : V) {x y : graphCoverVertex root}
    (e : x ⟶ y) :
    (graphCoverSymmetricFreeGroupoidMap root).map (Sum.inl e) =
      (Quiver.FreeGroupoid.of V).map e.1 := by sorry

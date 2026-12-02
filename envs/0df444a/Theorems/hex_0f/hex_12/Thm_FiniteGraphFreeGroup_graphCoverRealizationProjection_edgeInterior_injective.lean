-- Prove2me | Theorems.hex_0f.hex_12.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_edgeInterior_injective
-- name    : FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:18.095774+00:00
-- url     : https://prove2.me/theorems/0f12410a-c9b8-51c4-aa31-ae2ce1df2011
-- title:
--   Finite Graph Free Group: graph Cover Realization Projection edge Interior injective
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Realization Projection edge Interior injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1328-L1366
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1328-L1366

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

theorem FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_injective
    {V : Type u} [Quiver.{u} V] {root : V}
    (d : Quiver.Total (graphCoverVertex root)) :
    Set.InjOn (graphCoverRealizationProjection root)
      (graphEdgeInterior d) := by sorry

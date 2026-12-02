-- Prove2me | Theorems.hex_2d.hex_fa.Thm_FiniteGraphFreeGroup_graphVertexStarPre_disjoint
-- name    : FiniteGraphFreeGroup.graphVertexStarPre_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:06:17.992711+00:00
-- url     : https://prove2.me/theorems/2dfa5078-aed7-55f6-8c44-1d4d339c1a39
-- title:
--   Finite Graph Free Group: graph Vertex Star Pre disjoint
-- statement:
--   The Finite Graph Free Group construction uses the graph Vertex Star Pre disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L96-L117
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L96-L117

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

theorem FiniteGraphFreeGroup.graphVertexStarPre_disjoint {V : Type u} [Quiver.{u} V]
    {v w : V} (hvw : v ≠ w) :
    Disjoint (graphVertexStarPre v) (graphVertexStarPre w) := by sorry

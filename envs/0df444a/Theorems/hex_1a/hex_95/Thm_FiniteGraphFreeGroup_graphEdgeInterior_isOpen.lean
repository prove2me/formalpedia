-- Prove2me | Theorems.hex_1a.hex_95.Thm_FiniteGraphFreeGroup_graphEdgeInterior_isOpen
-- name    : FiniteGraphFreeGroup.graphEdgeInterior_isOpen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:05:57.813986+00:00
-- url     : https://prove2.me/theorems/1a954c97-7ac9-5c0f-b3dd-ce9ca85652e5
-- title:
--   Finite Graph Free Group: graph Edge Interior is Open
-- statement:
--   The Finite Graph Free Group construction uses the graph Edge Interior is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L174-L177
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L174-L177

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

theorem FiniteGraphFreeGroup.graphEdgeInterior_isOpen {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) : IsOpen (graphEdgeInterior e) := by sorry

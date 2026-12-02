-- Prove2me | Theorems.hex_3f.hex_03.Thm_FiniteGraphFreeGroup_graphFreeGroupoidToTopological_restrict
-- name    : FiniteGraphFreeGroup.graphFreeGroupoidToTopological_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:01:51.017198+00:00
-- url     : https://prove2.me/theorems/3f037275-4d4b-5a42-b810-fcc7e8d631d3
-- title:
--   Finite Graph Free Group: graph Free Groupoid To Topological restrict
-- statement:
--   The Finite Graph Free Group construction uses the graph Free Groupoid To Topological restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L297-L301
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L297-L301

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.graphFreeGroupoidToTopological_restrict {V : Type u} [Quiver.{u} V] :
    (Quiver.FreeGroupoid.of V ⋙q
      (graphFreeGroupoidToTopological (V := V)).toPrefunctor) =
      graphRealizationQuiverMap (V := V) := by sorry

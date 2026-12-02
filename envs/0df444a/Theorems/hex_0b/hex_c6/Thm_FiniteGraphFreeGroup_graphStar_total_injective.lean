-- Prove2me | Theorems.hex_0b.hex_c6.Thm_FiniteGraphFreeGroup_graphStar_total_injective
-- name    : FiniteGraphFreeGroup.graphStar_total_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:55.980953+00:00
-- url     : https://prove2.me/theorems/0bc6ffc9-beae-5007-8bec-6815341f7b6e
-- title:
--   Finite Graph Free Group: graph Star total injective
-- statement:
--   The Finite Graph Free Group construction uses the graph Star total injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L475-L480
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L475-L480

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

theorem FiniteGraphFreeGroup.graphStar_total_injective {V : Type u} [Quiver.{u} V]
    {x : V} : Function.Injective (fun s : Quiver.Star x =>
      (⟨x, s.1, s.2⟩ : Quiver.Total V)) := by sorry

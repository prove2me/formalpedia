-- Prove2me | Theorems.hex_3c.hex_7b.Thm_MarshallHall_GeneralGrushko_pathRead_mem_closure_allArrowLabels
-- name    : MarshallHall.GeneralGrushko.pathRead_mem_closure_allArrowLabels
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:17:57.135464+00:00
-- url     : https://prove2.me/theorems/3c7bf7a4-0d65-53c3-a16b-a9e98da503d4
-- title:
--   General Grushko: path Read mem closure all Arrow Labels
-- statement:
--   The General Grushko construction uses the path Read mem closure all Arrow Labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L498-L512
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L498-L512

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.pathRead_mem_closure_allArrowLabels
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    {a b : V} (p : @Quiver.Path V qV a b) :
    L.pathRead p ∈
      Subgroup.closure (Set.range (fun e : AllArrow (V := V) =>
        separatedMap (allArrowLabel L e))) := by sorry

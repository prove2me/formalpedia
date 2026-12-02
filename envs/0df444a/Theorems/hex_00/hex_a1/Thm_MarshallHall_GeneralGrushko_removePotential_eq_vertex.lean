-- Prove2me | Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
-- name    : MarshallHall.GeneralGrushko.removePotential_eq_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:26.654831+00:00
-- url     : https://prove2.me/theorems/00a1c00a-faaf-541c-8df4-d9d682d4f9fc
-- title:
--   General Grushko: remove Potential eq vertex
-- statement:
--   The General Grushko construction uses the remove Potential eq vertex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L654-L658
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L654-L658

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.removePotential_eq_vertex {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool) :
    removePotential (v := v) L e₀ color v = separatedMap (allArrowLabel L e₀) := by sorry

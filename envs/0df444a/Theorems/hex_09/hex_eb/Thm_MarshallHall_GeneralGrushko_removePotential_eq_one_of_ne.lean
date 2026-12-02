-- Prove2me | Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
-- name    : MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:41.394095+00:00
-- url     : https://prove2.me/theorems/09ebbec7-70a2-5dbb-81dd-ec3ee28a3bf3
-- title:
--   General Grushko: remove Potential eq one of ne
-- statement:
--   The General Grushko construction uses the remove Potential eq one of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L660-L664
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L660-L664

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

theorem MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool) {x : V} (hx : x ≠ v) :
    removePotential (v := v) L e₀ color x = 1 := by sorry

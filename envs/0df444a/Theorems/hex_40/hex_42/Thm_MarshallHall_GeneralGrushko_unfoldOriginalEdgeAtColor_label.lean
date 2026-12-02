-- Prove2me | Theorems.hex_40.hex_42.Thm_MarshallHall_GeneralGrushko_unfoldOriginalEdgeAtColor_label
-- name    : MarshallHall.GeneralGrushko.unfoldOriginalEdgeAtColor_label
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:03.094427+00:00
-- url     : https://prove2.me/theorems/4042cf2b-4d3a-5d2d-9835-84967d7fbb2b
-- title:
--   General Grushko: unfold Original Edge At Color label
-- statement:
--   The General Grushko construction uses the unfold Original Edge At Color label property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L353-L359
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L353-L359

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.unfoldOriginalEdgeAtColor_label
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y)
    (color : Bool) (hc : unfoldEdgeColor L (allArrowOf e) = color) :
    unfoldEdgeLabel L e₀
        (unfoldOriginalEdgeAtColor L e₀ e color hc).1 = L.label e := by sorry

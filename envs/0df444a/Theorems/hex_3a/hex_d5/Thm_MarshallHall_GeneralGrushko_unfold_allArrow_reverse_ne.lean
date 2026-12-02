-- Prove2me | Theorems.hex_3a.hex_d5.Thm_MarshallHall_GeneralGrushko_unfold_allArrow_reverse_ne
-- name    : MarshallHall.GeneralGrushko.unfold_allArrow_reverse_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:15.950907+00:00
-- url     : https://prove2.me/theorems/3ad50eaa-ca8e-5feb-8d5f-d799b27dfa09
-- title:
--   General Grushko: unfold all Arrow reverse ne
-- statement:
--   The General Grushko construction uses the unfold all Arrow reverse ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L516-L550
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L516-L550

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

theorem MarshallHall.GeneralGrushko.unfold_allArrow_reverse_ne
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    (hfree : ReverseFree (V := V)) :
    letI : Fintype (UnfoldVertex (allArrowSource e₀)) :=
      unfoldVertexFintype (allArrowSource e₀)
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
      unfoldQuiver L e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse L e₀
    letI (x y : UnfoldVertex (allArrowSource e₀)) : Fintype (x ⟶ y) :=
      unfoldQuiverHomFintype L e₀ x y
    ∀ e : @AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀), allArrowReverse e ≠ e := by sorry

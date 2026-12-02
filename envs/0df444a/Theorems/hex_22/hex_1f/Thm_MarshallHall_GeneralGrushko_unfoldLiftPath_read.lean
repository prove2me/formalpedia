-- Prove2me | Theorems.hex_22.hex_1f.Thm_MarshallHall_GeneralGrushko_unfoldLiftPath_read
-- name    : MarshallHall.GeneralGrushko.unfoldLiftPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:47.982984+00:00
-- url     : https://prove2.me/theorems/221f1dd9-38c8-5f04-973f-f12d2eeb5add
-- title:
--   General Grushko: unfold Lift Path read
-- statement:
--   The General Grushko construction uses the unfold Lift Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L898-L915
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L898-L915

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

theorem MarshallHall.GeneralGrushko.unfoldLiftPath_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V}
    (p : @Quiver.Path V _ x y) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _ (unfoldLiftPath L e₀ p)) =
      L.pathRead p := by sorry

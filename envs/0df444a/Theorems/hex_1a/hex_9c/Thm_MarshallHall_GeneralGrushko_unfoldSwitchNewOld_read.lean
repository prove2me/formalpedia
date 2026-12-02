-- Prove2me | Theorems.hex_1a.hex_9c.Thm_MarshallHall_GeneralGrushko_unfoldSwitchNewOld_read
-- name    : MarshallHall.GeneralGrushko.unfoldSwitchNewOld_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:56.197236+00:00
-- url     : https://prove2.me/theorems/1a9ca541-8b5d-50cd-9c33-ac90a5b0a122
-- title:
--   General Grushko: unfold Switch New Old read
-- statement:
--   The General Grushko construction uses the unfold Switch New Old read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L649-L666
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L649-L666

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

theorem MarshallHall.GeneralGrushko.unfoldSwitchNewOld_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _ (unfoldSwitchNewOld L e₀)) = 1 := by sorry

-- Prove2me | Theorems.hex_01.hex_b8.Thm_MarshallHall_GeneralGrushko_unfoldSymmLiftArrow_read
-- name    : MarshallHall.GeneralGrushko.unfoldSymmLiftArrow_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:48.561804+00:00
-- url     : https://prove2.me/theorems/01b8b499-c81c-5756-87dc-3758967f9e75
-- title:
--   General Grushko: unfold Symm Lift Arrow read
-- statement:
--   The General Grushko construction uses the unfold Symm Lift Arrow read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L955-L976
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L955-L976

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

theorem MarshallHall.GeneralGrushko.unfoldSymmLiftArrow_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) x y) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _ (unfoldSymmLiftArrow L e₀ e)) =
      separatedMap (L.symmLabel e) := by sorry

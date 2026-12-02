-- Prove2me | Theorems.hex_1d.hex_7d.Thm_MarshallHall_GeneralGrushko_allArrowLabel_reverse
-- name    : MarshallHall.GeneralGrushko.allArrowLabel_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:57.130605+00:00
-- url     : https://prove2.me/theorems/1d7dc4a8-b6ab-5695-94b6-41684e4e446e
-- title:
--   General Grushko: all Arrow Label reverse
-- statement:
--   The General Grushko construction uses the all Arrow Label reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L181-L188
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L181-L188

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.allArrowLabel_reverse
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e : AllArrow (V := V)) :
    allArrowLabel L (allArrowReverse e) =
      factorWordInv (allArrowLabel L e) := by sorry

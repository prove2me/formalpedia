-- Prove2me | Theorems.hex_47.hex_29.Thm_MarshallHall_GeneralGrushko_edgeRepresentative_card_mul_two
-- name    : MarshallHall.GeneralGrushko.edgeRepresentative_card_mul_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:53.314319+00:00
-- url     : https://prove2.me/theorems/4729559b-7cb0-5ac2-b32c-05e0b20af4c4
-- title:
--   General Grushko: edge Representative card mul two
-- statement:
--   The General Grushko construction uses the edge Representative card mul two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L167-L172
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L167-L172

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

theorem MarshallHall.GeneralGrushko.edgeRepresentative_card_mul_two
    (hfree : ReverseFree (V := V)) :
    Fintype.card (EdgeRepresentative (V := V)) * 2 =
      Fintype.card (AllArrow (V := V)) := by sorry

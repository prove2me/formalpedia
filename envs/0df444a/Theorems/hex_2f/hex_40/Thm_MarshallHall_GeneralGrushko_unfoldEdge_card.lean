-- Prove2me | Theorems.hex_2f.hex_40.Thm_MarshallHall_GeneralGrushko_unfoldEdge_card
-- name    : MarshallHall.GeneralGrushko.unfoldEdge_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:31.052088+00:00
-- url     : https://prove2.me/theorems/2f40f5ea-7cc3-5a04-8fa5-8b2a11f9ba32
-- title:
--   General Grushko: unfold Edge card
-- statement:
--   The General Grushko construction uses the unfold Edge card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L431-L437
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L431-L437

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

theorem MarshallHall.GeneralGrushko.unfoldEdge_card
    (e₀ : AllArrow (V := V)) :
    Fintype.card (UnfoldEdge (V := V) e₀) =
      Fintype.card (AllArrow (V := V)) + 2 := by sorry

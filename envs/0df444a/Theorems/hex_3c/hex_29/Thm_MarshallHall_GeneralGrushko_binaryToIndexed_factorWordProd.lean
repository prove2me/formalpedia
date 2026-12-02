-- Prove2me | Theorems.hex_3c.hex_29.Thm_MarshallHall_GeneralGrushko_binaryToIndexed_factorWordProd
-- name    : MarshallHall.GeneralGrushko.binaryToIndexed_factorWordProd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:22.92517+00:00
-- url     : https://prove2.me/theorems/3c29dd6f-7fb2-5509-914b-7c42d813bd90
-- title:
--   General Grushko: binary To Indexed factor Word Prod
-- statement:
--   The General Grushko construction uses the binary To Indexed factor Word Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L159-L166
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L159-L166

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryToIndexed_factorWordProd (u : List (Sum G H)) :
    binaryToIndexed (G := G) (H := H) (factorWordProd u) =
      (u.map (binaryLetterToIndexed (G := G) (H := H))).prod := by sorry

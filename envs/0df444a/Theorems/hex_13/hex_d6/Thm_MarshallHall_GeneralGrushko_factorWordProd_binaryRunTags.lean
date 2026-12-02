-- Prove2me | Theorems.hex_13.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordProd_binaryRunTags
-- name    : MarshallHall.GeneralGrushko.factorWordProd_binaryRunTags
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:48.178065+00:00
-- url     : https://prove2.me/theorems/13d68d8f-d6b2-5e1c-ae24-f0ff0ae13c7a
-- title:
--   General Grushko: factor Word Prod binary Run Tags
-- statement:
--   The General Grushko construction uses the factor Word Prod binary Run Tags property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L218-L228
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L218-L228

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.factorWordProd_binaryRunTags (u : List (Sum G H)) :
    factorWordProd (G := G) (H := H) (binaryRunTags u) =
      factorWordProd (G := G) (H := H) u := by sorry

-- Prove2me | Theorems.hex_3e.hex_5d.Thm_MarshallHall_GeneralGrushko_factorWordProd_map_inl
-- name    : MarshallHall.GeneralGrushko.factorWordProd_map_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:31.553506+00:00
-- url     : https://prove2.me/theorems/3e5d21e9-1cc9-5478-9200-9c530396b8cd
-- title:
--   General Grushko: factor Word Prod map inl
-- statement:
--   The General Grushko construction uses the factor Word Prod map inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L109-L116
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L109-L116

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

theorem MarshallHall.GeneralGrushko.factorWordProd_map_inl (l : List G) :
    factorWordProd (G := G) (H := H) (l.map Sum.inl) = inl l.prod := by sorry

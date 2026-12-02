-- Prove2me | Theorems.hex_23.hex_23.Thm_P2M_MarshallHall_GeneralGrushko_binaryRunTag__ne_one_of_factorWordProd_ne_one_8ec09444d564
-- name    : P2M_MarshallHall_GeneralGrushko_binaryRunTag__ne_one_of_factorWordProd_ne_one_8ec09444d564
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:48.639321+00:00
-- url     : https://prove2.me/theorems/2323c3b9-a0d1-520e-a665-673b644daa6e
-- title:
--   P2 M Marshall Hall General Grushko binary Run Tag  ne one of factor Word Prod ne one 8ec09444d564: P2 M Marshall Hall General Grushko binary Run Tag  ne one of factor Word Prod ne one 8ec09444d564
-- statement:
--   The P2 M Marshall Hall General Grushko binary Run Tag  ne one of factor Word Prod ne one 8ec09444d564 construction uses the P2 M Marshall Hall General Grushko binary Run Tag  ne one of factor Word Prod ne one 8ec09444d564 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L230-L245
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L230-L245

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

theorem P2M_MarshallHall_GeneralGrushko_binaryRunTag__ne_one_of_factorWordProd_ne_one_8ec09444d564
    {v : List (Sum G H)} {u : List (Sum G H)}
    (hv : v ∈ binaryRuns (G := G) (H := H) u)
    (hprod : factorWordProd (G := G) (H := H) v ≠ 1) :
    binaryRunTag' (G := G) (H := H) v ≠ Sum.inl 1 ∧
      binaryRunTag' (G := G) (H := H) v ≠ Sum.inr 1 := by sorry

alias «MarshallHall».«GeneralGrushko».«binaryRunTag'_ne_one_of_factorWordProd_ne_one» := P2M_MarshallHall_GeneralGrushko_binaryRunTag__ne_one_of_factorWordProd_ne_one_8ec09444d564

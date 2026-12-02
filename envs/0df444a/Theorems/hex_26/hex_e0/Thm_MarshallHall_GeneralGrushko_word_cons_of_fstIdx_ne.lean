-- Prove2me | Theorems.hex_26.hex_e0.Thm_MarshallHall_GeneralGrushko_word_cons_of_fstIdx_ne
-- name    : MarshallHall.GeneralGrushko.word_cons_of_fstIdx_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:08:00.404951+00:00
-- url     : https://prove2.me/theorems/26e0f70c-df85-5c8c-9dd3-3be53dbd4da1
-- title:
--   General Grushko: word cons of fst Idx ne
-- statement:
--   The General Grushko construction uses the word cons of fst Idx ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L503-L531
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L503-L531

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.word_cons_of_fstIdx_ne {b : Bool}
    (a : binaryFamily G H b)
    (x : binaryIndexedProduct (G := G) (H := H))
    (hidx : (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x).fstIdx ≠ some b)
    (ha : a ≠ 1) :
    Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
        (Monoid.CoprodI.of a * x) =
      Monoid.CoprodI.Word.cons a
        (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x) hidx ha := by sorry

-- Prove2me | Theorems.hex_21.hex_c8.Thm_MarshallHall_GeneralGrushko_word_length_factor_mul
-- name    : MarshallHall.GeneralGrushko.word_length_factor_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:11:54.409659+00:00
-- url     : https://prove2.me/theorems/21c879c7-2e64-5f46-9ab3-c2340932a6ec
-- title:
--   General Grushko: word length factor mul
-- statement:
--   The General Grushko construction uses the word length factor mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L577-L593
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L577-L593

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.word_length_factor_mul {b : Bool}
    (a : binaryFamily G H b)
    (x : binaryIndexedProduct (G := G) (H := H)) :
    (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
        (Monoid.CoprodI.of a * x)).toList.length =
      if a * (Monoid.CoprodI.Word.equivPair b
          (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).head = 1 then
        (Monoid.CoprodI.Word.equivPair b
          (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).tail.toList.length
      else
        (Monoid.CoprodI.Word.equivPair b
          (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).tail.toList.length + 1 := by sorry

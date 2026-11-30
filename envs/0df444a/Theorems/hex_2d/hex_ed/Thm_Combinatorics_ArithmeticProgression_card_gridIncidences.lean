-- Prove2me | Theorems.hex_2d.hex_ed.Thm_Combinatorics_ArithmeticProgression_card_gridIncidences
-- name    : Combinatorics.ArithmeticProgression.card_gridIncidences
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:20.576801+00:00
-- url     : https://prove2.me/theorems/2dedbeb6-c697-50e5-b29a-045959f190ab
-- title:
--   Arithmetic Progression: card grid Incidences
-- statement:
--   The Arithmetic Progression construction uses the card grid Incidences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L43-L49
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L43-L49

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression

theorem Combinatorics.ArithmeticProgression.card_gridIncidences (m n D : ℕ) (A : Finset ℕ) :
    #(gridIncidences m n D A) =
      ∑ p ∈ grids m n D, #(indicesIn m A p) := by sorry

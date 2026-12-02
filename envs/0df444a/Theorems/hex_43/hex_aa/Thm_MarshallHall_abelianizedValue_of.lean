-- Prove2me | Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
-- name    : MarshallHall.abelianizedValue_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:02.311566+00:00
-- url     : https://prove2.me/theorems/43aa09e9-e8d2-5110-a58c-1b1febf17620
-- title:
--   Marshall Hall: abelianized Value of
-- statement:
--   The Marshall Hall construction uses the abelianized Value of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Grushko.lean#L158-L159
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Grushko.lean#L158-L159

import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall

theorem MarshallHall.abelianizedValue_of {α : Type u} (a : α) :
    abelianizedValue (FreeGroup.of a) = FreeAbelianGroup.of a := by sorry

attribute [defeq] MarshallHall.abelianizedValue_of

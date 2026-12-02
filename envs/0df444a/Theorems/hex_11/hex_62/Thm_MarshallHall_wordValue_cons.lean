-- Prove2me | Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
-- name    : MarshallHall.wordValue_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:32.896609+00:00
-- url     : https://prove2.me/theorems/11627aa2-5b0a-529e-b411-3c21837b2b4a
-- title:
--   Marshall Hall: word Value cons
-- statement:
--   The Marshall Hall construction uses the word Value cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L43-L44
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L43-L44

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]

theorem MarshallHall.wordValue_cons (x : α × Bool) (w : List (α × Bool)) :
    wordValue (x :: w) = signedLetter x * wordValue w := by sorry

attribute [defeq] MarshallHall.wordValue_cons

-- Prove2me | Theorems.hex_3b.hex_40.Thm_MarshallHall_GeneralGrushko_separated_right_closure
-- name    : MarshallHall.GeneralGrushko.separated_right_closure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:56:39.005166+00:00
-- url     : https://prove2.me/theorems/3b40b96a-1a80-5868-a233-670ac57e3c90
-- title:
--   General Grushko: separated right closure
-- statement:
--   The General Grushko construction uses the separated right closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L157-L190
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L157-L190

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko

theorem MarshallHall.GeneralGrushko.separated_right_closure {n : ℕ} (s : Fin n → Sum G H)
    (hs : Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤) :
    Subgroup.closure (rightGenerators s : Set H) = ⊤ := by sorry

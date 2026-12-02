-- Prove2me | Theorems.hex_42.hex_fe.Thm_MarshallHall_GeneralGrushko_binaryReducedLetters_mem_ne_one
-- name    : MarshallHall.GeneralGrushko.binaryReducedLetters_mem_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:11:35.836866+00:00
-- url     : https://prove2.me/theorems/42fe5eab-bdab-5c11-90ad-dcc714e3699f
-- title:
--   General Grushko: binary Reduced Letters mem ne one
-- statement:
--   The General Grushko construction uses the binary Reduced Letters mem ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L438-L443
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L438-L443

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryReducedLetters_mem_ne_one (x : G ∗ H)
    {a : Sum G H} (ha : a ∈ binaryReducedLetters (G := G) (H := H) x) :
    a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1 := by sorry

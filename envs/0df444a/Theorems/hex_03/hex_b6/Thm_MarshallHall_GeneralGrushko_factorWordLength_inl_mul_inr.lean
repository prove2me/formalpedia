-- Prove2me | Theorems.hex_03.hex_b6.Thm_MarshallHall_GeneralGrushko_factorWordLength_inl_mul_inr
-- name    : MarshallHall.GeneralGrushko.factorWordLength_inl_mul_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:12:24.612423+00:00
-- url     : https://prove2.me/theorems/03b689b0-42ea-5f9e-a88e-0126ef670254
-- title:
--   General Grushko: factor Word Length inl mul inr
-- statement:
--   The General Grushko construction uses the factor Word Length inl mul inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L801-L817
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L801-L817

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.factorWordLength_inl_mul_inr (g : G) (h : H)
    (hg : g ≠ 1) (hh : h ≠ 1) :
    factorWordLength (inl g * inr h) = 2 := by sorry

-- Prove2me | Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
-- name    : MarshallHall.binaryFreeProductEquiv_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:53:59.616427+00:00
-- url     : https://prove2.me/theorems/16247724-66f0-50b3-86d0-108319a9242c
-- title:
--   Marshall Hall: binary Free Product Equiv inl
-- statement:
--   The Marshall Hall construction uses the binary Free Product Equiv inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Grushko.lean#L122-L132
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Grushko.lean#L122-L132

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

theorem MarshallHall.binaryFreeProductEquiv_inl {α β : Type u} (x : FreeGroup α) :
    binaryFreeProductEquiv (α := α) (β := β) (Monoid.Coprod.inl x) =
      FreeGroup.map Sum.inl x := by sorry

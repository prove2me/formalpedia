-- Prove2me | Theorems.hex_1f.hex_2e.Thm_MarshallHall_isFreeFactor_of_basis_support
-- name    : MarshallHall.isFreeFactor_of_basis_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:56:08.526635+00:00
-- url     : https://prove2.me/theorems/1f2e5493-3ba0-58b6-a256-b6a1f752ae50
-- title:
--   Marshall Hall: is Free Factor of basis support
-- statement:
--   The Marshall Hall construction uses the is Free Factor of basis support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FreeFactor.lean#L223-L243
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FreeFactor.lean#L223-L243

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Logic.Equiv.Set
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall

theorem MarshallHall.isFreeFactor_of_basis_support {X K : Type u} [Group K]
    (H : Subgroup K) (B : FreeGroupBasis X K) (Y : Set X)
    (hY : ∀ y : Y, B y ∈ H)
    (hH : ∀ h : H, ∃ w : FreeGroup Y,
      B.repr (h : K) = FreeGroup.map (fun y : Y => (y : X)) w) :
    IsFreeFactor H := by sorry

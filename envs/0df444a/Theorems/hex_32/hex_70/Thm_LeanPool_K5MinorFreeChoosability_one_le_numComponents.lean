-- Prove2me | Theorems.hex_32.hex_70.Thm_LeanPool_K5MinorFreeChoosability_one_le_numComponents
-- name    : LeanPool.K5MinorFreeChoosability.one_le_numComponents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:08:59.608573+00:00
-- url     : https://prove2.me/theorems/3270aba4-a351-5b92-ab03-633c605a65ab
-- title:
--   K5 Minor Free Choosability: one le num Components
-- statement:
--   The K5 Minor Free Choosability construction uses the one le num Components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L145-L148
-- source:
--   https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L145-L148

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}

theorem LeanPool.K5MinorFreeChoosability.one_le_numComponents {D : Type*} [Finite D] [Nonempty D] (σ α : Perm D) :
    1 ≤ numComponents σ α := by sorry

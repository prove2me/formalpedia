-- Prove2me | Theorems.hex_12.hex_a7.Thm_MoserTardos_Pseudorandom_pw_nonneg
-- name    : MoserTardos.Pseudorandom.pw_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:40:38.209573+00:00
-- url     : https://prove2.me/theorems/12a78ad1-ea25-402c-ac1c-9a8823cf215d
-- title:
--   Pseudorandom: pw nonneg
-- statement:
--   The Pseudorandom construction uses the pw nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L45-L46
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L45-L46

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
omit [DecidableEq ι]

theorem MoserTardos.Pseudorandom.pw_nonneg (hP : IsPMF P) (ω : ι → α) : 0 ≤ pw P ω := by sorry

alias «Pseudorandom».«pw_nonneg» := MoserTardos.Pseudorandom.pw_nonneg

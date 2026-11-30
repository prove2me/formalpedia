-- Prove2me | Theorems.hex_42.hex_c0.Thm_MoserTardos_Pseudorandom_pProb_le_one
-- name    : MoserTardos.Pseudorandom.pProb_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:04:35.482293+00:00
-- url     : https://prove2.me/theorems/42c03085-b3ec-4ac8-9d34-eb4a2ecac980
-- title:
--   Pseudorandom: p Prob le one
-- statement:
--   The Pseudorandom construction uses the p Prob le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L126-L130
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L126-L130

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

theorem MoserTardos.Pseudorandom.pProb_le_one (hP : IsPMF P) (S : (ι → α) → Prop) : pProb P S ≤ 1 := by sorry

alias «Pseudorandom».«pProb_le_one» := MoserTardos.Pseudorandom.pProb_le_one

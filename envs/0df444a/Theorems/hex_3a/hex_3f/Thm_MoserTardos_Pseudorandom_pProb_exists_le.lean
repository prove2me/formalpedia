-- Prove2me | Theorems.hex_3a.hex_3f.Thm_MoserTardos_Pseudorandom_pProb_exists_le
-- name    : MoserTardos.Pseudorandom.pProb_exists_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:05:54.490209+00:00
-- url     : https://prove2.me/theorems/3a3f03c1-5ab0-40c4-9a62-bf748b5fca7d
-- title:
--   Pseudorandom: p Prob exists le
-- statement:
--   Union bound.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L142-L154
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L142-L154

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

theorem MoserTardos.Pseudorandom.pProb_exists_le {κ : Type*} (hP : IsPMF P) (s : Finset κ) (S : κ → (ι → α) → Prop) :
    pProb P (fun ω => ∃ k ∈ s, S k ω) ≤ ∑ k ∈ s, pProb P (S k) := by sorry

alias «Pseudorandom».«pProb_exists_le» := MoserTardos.Pseudorandom.pProb_exists_le

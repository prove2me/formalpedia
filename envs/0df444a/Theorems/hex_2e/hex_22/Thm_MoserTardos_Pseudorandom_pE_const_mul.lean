-- Prove2me | Theorems.hex_2e.hex_22.Thm_MoserTardos_Pseudorandom_pE_const_mul
-- name    : MoserTardos.Pseudorandom.pE_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:40:51.95121+00:00
-- url     : https://prove2.me/theorems/2e22fcae-e9d7-4176-871a-80f2a094103b
-- title:
--   Pseudorandom: p E const mul
-- statement:
--   The Pseudorandom construction uses the p E const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L67-L70
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L67-L70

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

theorem MoserTardos.Pseudorandom.pE_const_mul (c : ℝ) (f : (ι → α) → ℝ) : pE P (fun ω => c * f ω) = c * pE P f := by sorry

alias «Pseudorandom».«pE_const_mul» := MoserTardos.Pseudorandom.pE_const_mul

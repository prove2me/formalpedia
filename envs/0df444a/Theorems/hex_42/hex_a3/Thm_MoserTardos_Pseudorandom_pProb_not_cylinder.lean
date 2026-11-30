-- Prove2me | Theorems.hex_42.hex_a3.Thm_MoserTardos_Pseudorandom_pProb_not_cylinder
-- name    : MoserTardos.Pseudorandom.pProb_not_cylinder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:14:24.703736+00:00
-- url     : https://prove2.me/theorems/42a35dab-6abf-43f9-a5c9-90da3f778076
-- title:
--   Pseudorandom: p Prob not cylinder
-- statement:
--   Probability of the complement of a cylinder event.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L237-L239
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L237-L239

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

theorem MoserTardos.Pseudorandom.pProb_not_cylinder (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ¬ ∀ i ∈ S, ω i = x i) = 1 - ∏ i ∈ S, P i (x i) := by sorry

alias «Pseudorandom».«pProb_not_cylinder» := MoserTardos.Pseudorandom.pProb_not_cylinder

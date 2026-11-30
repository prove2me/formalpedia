-- Prove2me | Theorems.hex_20.hex_1c.Thm_MoserTardos_Pseudorandom_pProb_cylinder
-- name    : MoserTardos.Pseudorandom.pProb_cylinder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:53:17.051552+00:00
-- url     : https://prove2.me/theorems/201cb766-50ff-521a-80b9-96247c9ea965
-- title:
--   Pseudorandom: p Prob cylinder
-- statement:
--   Probability of a cylinder event: prescribed values on a finite set of coordinates.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L215-L234
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L215-L234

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

theorem MoserTardos.Pseudorandom.pProb_cylinder (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ∀ i ∈ S, ω i = x i) = ∏ i ∈ S, P i (x i) := by sorry

alias «Pseudorandom».«pProb_cylinder» := MoserTardos.Pseudorandom.pProb_cylinder

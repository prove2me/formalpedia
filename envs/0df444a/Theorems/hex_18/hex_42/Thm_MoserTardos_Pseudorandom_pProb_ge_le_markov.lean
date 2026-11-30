-- Prove2me | Theorems.hex_18.hex_42.Thm_MoserTardos_Pseudorandom_pProb_ge_le_markov
-- name    : MoserTardos.Pseudorandom.pProb_ge_le_markov
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:13:47.36981+00:00
-- url     : https://prove2.me/theorems/18428fbc-a6bc-4b09-81db-329d6e289a2f
-- title:
--   Pseudorandom: p Prob ge le markov
-- statement:
--   Probability of the event that a function is at least `t` is at most `E f / t`
--   (Markov's inequality, for nonnegative `f`).
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L192-L201
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L192-L201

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

theorem MoserTardos.Pseudorandom.pProb_ge_le_markov (hP : IsPMF P) {f : (ι → α) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ}
    (ht : 0 < t) : pProb P (fun ω => t ≤ f ω) ≤ pE P f / t := by sorry

alias «Pseudorandom».«pProb_ge_le_markov» := MoserTardos.Pseudorandom.pProb_ge_le_markov

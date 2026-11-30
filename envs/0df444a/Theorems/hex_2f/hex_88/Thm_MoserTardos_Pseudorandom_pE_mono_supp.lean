-- Prove2me | Theorems.hex_2f.hex_88.Thm_MoserTardos_Pseudorandom_pE_mono_supp
-- name    : MoserTardos.Pseudorandom.pE_mono_supp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:04:31.934661+00:00
-- url     : https://prove2.me/theorems/2f887bab-0a11-4480-9720-bae8df307497
-- title:
--   Pseudorandom: p E mono supp
-- statement:
--   Monotonicity only needs the inequality on outcomes of positive weight.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L87-L92
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L87-L92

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

theorem MoserTardos.Pseudorandom.pE_mono_supp (hP : IsPMF P) {f g : (ι → α) → ℝ} (h : ∀ ω, 0 < pw P ω → f ω ≤ g ω) :
    pE P f ≤ pE P g := by sorry

alias «Pseudorandom».«pE_mono_supp» := MoserTardos.Pseudorandom.pE_mono_supp

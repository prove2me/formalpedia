-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pProb_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:49:10.560416+00:00
-- url     : https://prove2.me/submissions/f6bdf03c-ffa4-4255-9531-cec6fff4a1e6

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_9b.hex_97.Thm_MoserTardos_Pseudorandom_pE_mono

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
namespace Pseudorandom
theorem _root_.solution (hP : IsPMF P) {S T : (ι → α) → Prop} (h : ∀ ω, S ω → T ω) :
    pProb P S ≤ pProb P T := by
  classical
  unfold pProb
  refine pE_mono hP fun ω => ?_
  by_cases hs : S ω
  · simp [hs, h ω hs]
  · simp only [hs, if_false]; split_ifs <;> norm_num
end Pseudorandom

-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pE_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:41:56.620611+00:00
-- url     : https://prove2.me/submissions/d4c31885-88e1-487b-9bc5-d24e037d073d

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
namespace Pseudorandom
theorem _root_.solution (f g : (ι → α) → ℝ) : pE P (fun ω => f ω - g ω) = pE P f - pE P g := by
  unfold pE
  rw [← sum_sub_distrib]
  congr 1; funext ω; ring
end Pseudorandom

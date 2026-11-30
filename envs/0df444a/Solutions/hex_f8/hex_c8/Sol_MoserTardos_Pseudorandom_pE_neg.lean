-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pE_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:13:56.491287+00:00
-- url     : https://prove2.me/submissions/acf87387-a0e2-43cc-8d00-2a110413b127

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_2e.hex_22.Thm_MoserTardos_Pseudorandom_pE_const_mul

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
namespace Pseudorandom
theorem _root_.solution (f : (ι → α) → ℝ) : pE P (fun ω => -f ω) = -pE P f := by
  have := pE_const_mul (P := P) (-1) f
  simpa using this
end Pseudorandom

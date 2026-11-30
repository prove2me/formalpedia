-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pProb_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:48:23.4672+00:00
-- url     : https://prove2.me/submissions/d05b9747-6004-4c0a-9333-32d7578b8c90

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
theorem _root_.solution {S T : (ι → α) → Prop} (h : ∀ ω, S ω ↔ T ω) : pProb P S = pProb P T := by
  have : S = T := funext fun ω => propext (h ω)
  rw [this]
end Pseudorandom

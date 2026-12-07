-- Prove2me | solution 2 for OpenQuantumProblem35.permuteState_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:44.768481+00:00
-- url     : https://prove2.me/submissions/24f27c4a-4c9b-4f77-a4a1-a8feb98557f9

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
theorem solution {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) (x : Config n d) :
    permuteState π ψ x = ψ (permuteConfig π x) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)

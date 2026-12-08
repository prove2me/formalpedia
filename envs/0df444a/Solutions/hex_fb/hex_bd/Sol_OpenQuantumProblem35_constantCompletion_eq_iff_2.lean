-- Prove2me | solution 2 for OpenQuantumProblem35.constantCompletion_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:36.85593+00:00
-- url     : https://prove2.me/submissions/95b63727-c786-4155-80b8-3d4a81a0e4b9

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
theorem solution {n d : ℕ} (x : Config 1 d) (z : Config (n - 1) d) :
    z = constantCompletion (n := n) (d := d) x ↔ ∀ i, z i = x 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop

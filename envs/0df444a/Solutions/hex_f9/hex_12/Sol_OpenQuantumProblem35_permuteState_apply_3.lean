-- Prove2me | solution 3 for OpenQuantumProblem35.permuteState_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:01.287829+00:00
-- url     : https://prove2.me/submissions/f9fe2fce-b5d3-4818-8efb-89db9117d695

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold permuteState; try unfold permuteConfig; first | rfl | simp_all | ring | omega | grind | aesop)

-- Prove2me | solution 3 for OpenQuantumProblem35.permuteConfig_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:44:50.514728+00:00
-- url     : https://prove2.me/submissions/07464ce4-0ea6-486b-946b-7ea652813a51

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
theorem solution {n d : ℕ} (x : Config n d) :
    permuteConfig (Equiv.refl (Fin n)) x = x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold permuteConfig; try unfold Equiv.refl; first | rfl | omega | ring | norm_num | simp_all | grind)

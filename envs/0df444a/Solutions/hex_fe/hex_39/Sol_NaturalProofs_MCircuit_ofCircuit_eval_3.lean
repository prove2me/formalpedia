-- Prove2me | solution 3 for NaturalProofs.MCircuit.ofCircuit_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:02.883149+00:00
-- url     : https://prove2.me/submissions/5825dd0b-c1f3-4620-9ca5-22257d01cdd2

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (C : Circuit α) (x : α → Bool) (u : Unit) :
    (ofCircuit C).eval x u = C.eval x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofCircuit; try unfold eval; try unfold C.eval; first | rfl | ring | abel | norm_num | simp_all | grind)

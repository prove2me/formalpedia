-- Prove2me | solution 3 for NaturalProofs.MCircuit.mapOut_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:56:57.342262+00:00
-- url     : https://prove2.me/submissions/cf904e7a-f80b-473f-975f-30d1b991b06d

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (g : δ → γ) (C : MCircuit α γ) (x : α → Bool) (c : δ) :
    (C.mapOut g).eval x c = C.eval x (g c) := by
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
  | (try unfold C.mapOut; try unfold eval; try unfold C.eval; first | rfl | ring | abel | norm_num | simp_all | grind)

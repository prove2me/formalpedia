-- Prove2me | solution 3 for NaturalProofs.MCircuit.wires_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:05:43.603665+00:00
-- url     : https://prove2.me/submissions/6bb3855e-b761-423b-b544-53b2fb983d92

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (w : γ → Wire α) (x : α → Bool) (c : γ) :
    (wires w).eval x c = (w c).eval x [] := by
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
  | (try unfold wires; try unfold eval; first | rfl | ring | abel | norm_num | simp_all | grind)

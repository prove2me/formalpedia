-- Prove2me | solution 2 for NaturalProofs.MCircuit.ofCircuit_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:41:21.043474+00:00
-- url     : https://prove2.me/submissions/8af1d815-df58-499a-b8bc-73a9dab9c633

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

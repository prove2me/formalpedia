-- Prove2me | solution 2 for NaturalProofs.MCircuit.mapOut_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:54:46.511718+00:00
-- url     : https://prove2.me/submissions/e94d904d-d797-4a50-b210-61d185dde2f8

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for NaturalProofs.MCircuit.wires_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:03.204798+00:00
-- url     : https://prove2.me/submissions/cc30333c-b9c1-49ea-8268-aa54cc089219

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for NaturalProofs.MCircuit.wires_size
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:11:52.824765+00:00
-- url     : https://prove2.me/submissions/72ba9579-18c8-4e51-b4f5-64a5d99433ef

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (w : γ → Wire α) : (wires w).size = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

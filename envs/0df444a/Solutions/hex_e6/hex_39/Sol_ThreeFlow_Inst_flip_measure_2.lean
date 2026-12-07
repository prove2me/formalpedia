-- Prove2me | solution 2 for ThreeFlow.Inst.flip_measure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:00.880504+00:00
-- url     : https://prove2.me/submissions/f72c961e-331d-44ba-a8d4-2315384f97cb

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
theorem solution (e : E) : (I.flip e).measure = I.measure := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

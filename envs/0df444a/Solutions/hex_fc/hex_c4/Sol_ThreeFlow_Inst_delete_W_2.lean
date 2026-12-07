-- Prove2me | solution 2 for ThreeFlow.Inst.delete_W
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:11.371916+00:00
-- url     : https://prove2.me/submissions/c5c6a5f3-82aa-4974-b0b2-c4cc0b518d8e

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
theorem solution (I : Inst V E) (e : E) (s : ZMod 3) : (I.delete e s).W = I.W := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

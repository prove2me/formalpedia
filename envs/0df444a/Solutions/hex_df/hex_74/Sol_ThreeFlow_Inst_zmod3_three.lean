-- Prove2me | solution 1 for ThreeFlow.Inst.zmod3_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:33:59.604253+00:00
-- url     : https://prove2.me/submissions/ac554d05-3680-413b-aa80-130c57f64cc3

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
namespace ThreeFlow.Inst
theorem _root_.solution (x : ZMod 3) : x + x + x = 0 := by
  revert x
  decide
end ThreeFlow.Inst

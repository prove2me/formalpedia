-- Prove2me | solution 1 for ThreeFlow.Inst.flip_measure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:33:59.086626+00:00
-- url     : https://prove2.me/submissions/fc868f3e-0269-4bd6-9d58-62a93778d6ec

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
theorem _root_.solution (e : E) : (I.flip e).measure = I.measure := rfl
end ThreeFlow.Inst

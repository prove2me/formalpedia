-- Prove2me | solution 1 for ThreeFlow.Inst.delete_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:10:02.653155+00:00
-- url     : https://prove2.me/submissions/9408fd15-0044-4fa1-a31d-ff3e85570c2c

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
namespace ThreeFlow.Inst
theorem _root_.solution (I : Inst V E) (e : E) (s : ZMod 3) : (I.delete e s).W = I.W := rfl
end ThreeFlow.Inst

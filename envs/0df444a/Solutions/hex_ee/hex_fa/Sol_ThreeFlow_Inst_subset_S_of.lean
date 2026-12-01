-- Prove2me | solution 1 for ThreeFlow.Inst.subset_S_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:02.940492+00:00
-- url     : https://prove2.me/submissions/c66afe47-8d12-4467-886c-8c1ae6d7c516

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}
namespace ThreeFlow.Inst
theorem _root_.solution (hAW : A ⊆ I.W) : A ⊆ I.S := fun v hv => (mem_W.mp (hAW hv)).2
end ThreeFlow.Inst

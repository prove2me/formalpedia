-- Prove2me | solution 1 for ThreeFlow.Inst.z_mem_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:02.397333+00:00
-- url     : https://prove2.me/submissions/741c4e4e-2a6c-4e6f-91ca-a2ac92434ca0

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of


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
theorem _root_.solution (hI : I.Pre) (hAW : A ⊆ I.W) : I.z ∈ I.S \ A :=
  mem_sdiff.mpr ⟨hI.z_mem, z_not_mem_of hAW⟩
end ThreeFlow.Inst

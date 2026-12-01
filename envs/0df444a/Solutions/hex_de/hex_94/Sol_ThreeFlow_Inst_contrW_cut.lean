-- Prove2me | solution 1 for ThreeFlow.Inst.contrW_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:57.755877+00:00
-- url     : https://prove2.me/submissions/6426ad83-1562-4b8d-ab4f-86d2eec74b32

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_c2.hex_03.Thm_ThreeFlow_contrM_cut
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_c9.hex_22.Thm_ThreeFlow_Inst_contrW_B_inter
attribute [local simp] ThreeFlow.Inst.contrW_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}
namespace ThreeFlow.Inst
theorem _root_.solution (ha : a ∈ A) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ (I.contrW A a).W) :
    (I.contrW A a).d B = I.d (expand A a B) := by
  simp only [d, contrW]
  rw [contrM_cut I.M ha (contrW_B_inter ha hAW hB)]
end ThreeFlow.Inst

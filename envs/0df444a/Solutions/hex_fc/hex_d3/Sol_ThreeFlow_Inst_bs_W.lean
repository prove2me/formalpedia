-- Prove2me | solution 1 for ThreeFlow.Inst.bs_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:35:39.801233+00:00
-- url     : https://prove2.me/submissions/30f3b56a-b62a-46b6-a3f1-c7753b4db256

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.forty_z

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
theorem _root_.solution (hI : I.Good) : I.bs I.W = -I.β I.z := by
  have h1 : I.bs I.W + I.β I.z = 0 := by
    simp only [bs, W]
    rw [sum_erase_add _ _ hI.z_mem, ← hI.sum_β]
    exact sum_subset (subset_univ _) fun v _ hv => hI.β_out v hv
  linear_combination h1
end ThreeFlow.Inst

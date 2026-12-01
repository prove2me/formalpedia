-- Prove2me | solution 1 for ThreeFlow.Inst.cut_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:35:36.970415+00:00
-- url     : https://prove2.me/submissions/8b6f4fc6-fec4-47ba-a1ad-0e8ed24385da

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_04.hex_14.Thm_ThreeFlow_Inst_W_eq_sdiff
public import Theorems.hex_be.hex_05.Thm_ThreeFlow_cut_compl_eq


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
theorem _root_.solution (hI : I.Good) : I.M.cut I.W = I.M.cut {I.z} := by
  rw [W_eq_sdiff, cut_compl_eq hI.ends, singleton_inter_of_mem hI.z_mem]
end ThreeFlow.Inst

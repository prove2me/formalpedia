-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:47:32.188819+00:00
-- url     : https://prove2.me/submissions/391fa6f7-4a90-4697-a457-ff3ada022de1

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Theorems.hex_fd.hex_9a.Thm_SixFlow_MG_bd_neg
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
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
theorem _root_.solution (h : I.neg.Solvable) : I.Solvable := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨-f, fun e he => by simpa using h1 e he, fun e he => ?_, ?_⟩
  · have := h2 e he
    simp only [neg, Pi.neg_apply] at this ⊢
    rw [this, neg_neg]
  · rw [MG.bd_neg]
    change I.M.bd f = -I.β at h3
    rw [h3, neg_neg]
end ThreeFlow.Inst

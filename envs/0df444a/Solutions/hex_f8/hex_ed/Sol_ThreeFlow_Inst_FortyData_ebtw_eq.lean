-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.ebtw_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:34:35.24957+00:00
-- url     : https://prove2.me/submissions/263f2af9-9a20-4c0a-9787-505321858607

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_f9.hex_28.Thm_ThreeFlow_Inst_FortyData_p2_ne_q1
public import Theorems.hex_88.hex_74.Thm_ThreeFlow_Inst_FortyData_q2_ne_q1
public import Theorems.hex_d3.hex_00.Thm_ThreeFlow_Inst_FortyData_p2_ne_p1
public import Theorems.hex_82.hex_6c.Thm_ThreeFlow_Inst_FortyData_q2_ne_p1
public import Theorems.hex_d4.hex_59.Thm_ThreeFlow_Inst_FortyData_ends_p2
public import Theorems.hex_58.hex_ef.Thm_ThreeFlow_Inst_FortyData_ends_q2
public import Theorems.hex_06.hex_62.Thm_ThreeFlow_Inst_FortyData_mem_ebtw
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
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
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
open ThreeFlow.Inst.FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF
namespace ThreeFlow.Inst.FortyData
theorem _root_.solution (h4 : I.d {u} = 4) {B : Finset V} (huB : u ∉ B) (ha1 : a1 ∈ B) (hb1 : b1 ∈ B)
    (ha2 : a2 ∈ B) (hb2 : b2 ∈ B) : ebtw I.M {u} B = 4 := by
  have hsub : ({p1, q1, p2, q2} : Finset E) ⊆ I.M.act.filter fun e =>
      (I.M.src e ∈ ({u} : Finset V) ∧ I.M.tgt e ∈ B) ∨
        (I.M.src e ∈ B ∧ I.M.tgt e ∈ ({u} : Finset V)) := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hF.mem_ebtw hF.h1.hp ha1
    · exact hF.mem_ebtw hF.h1.hq hb1
    · exact hF.mem_ebtw hF.ends_p2 ha2
    · exact hF.mem_ebtw hF.ends_q2 hb2
  have hsub2 : (I.M.act.filter fun e => (I.M.src e ∈ ({u} : Finset V) ∧ I.M.tgt e ∈ B) ∨
      (I.M.src e ∈ B ∧ I.M.tgt e ∈ ({u} : Finset V))) ⊆ I.M.cut {u} := by
    intro e he
    rw [mem_filter] at he
    rw [MG.mem_cut]
    refine ⟨he.1, ?_⟩
    rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨h1, fun h => huB ((mem_singleton.mp h) ▸ h2)⟩
    · right
      exact ⟨fun h => huB ((mem_singleton.mp h) ▸ h1), h2⟩
  have hcard : ({p1, q1, p2, q2} : Finset E).card = 4 := by
    have a := hF.h1.hpq
    have b := hF.h2.hpq
    have c := hF.p2_ne_p1
    have d := hF.q2_ne_p1
    have e := hF.p2_ne_q1
    have f := hF.q2_ne_q1
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair b]
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm e, Ne.symm f⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨a, Ne.symm c, Ne.symm d⟩
  have l1 := card_le_card hsub
  have l2 := card_le_card hsub2
  unfold ebtw
  simp only [d] at h4
  omega
end ThreeFlow.Inst.FortyData

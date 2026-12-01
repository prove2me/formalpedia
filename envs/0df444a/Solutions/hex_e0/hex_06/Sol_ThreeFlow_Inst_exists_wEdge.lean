-- Prove2me | solution 1 for ThreeFlow.Inst.exists_wEdge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:46:56.768742+00:00
-- url     : https://prove2.me/submissions/38025097-4387-4889-8155-cc23c6891f3d

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_20.hex_63.Thm_ThreeFlow_Inst_ebtw_le_of_filter
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_9a.hex_5a.Thm_ThreeFlow_Inst_ne_W_of_not_mem
public import Theorems.hex_bc.hex_f6.Thm_ThreeFlow_cut_card_insert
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
theorem _root_.solution (hI : I.Good) (hW2 : 2 ≤ I.W.card) {x : V} (hx : x ∈ I.W)
    (hd : I.d I.W ≤ I.d {x}) : (wEdges I x).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hxY : x ∉ I.W.erase x := notMem_erase x _
  have hins := cut_card_insert I.M _ hxY
  rw [insert_erase hx] at hins
  have hle := ebtw_le_of_filter I.M hxY (wEdges I x) (fun e he hY =>
    mem_filter.mpr ⟨he, (mem_W.mp (mem_of_mem_erase hY)).1⟩)
  rw [hne, card_empty] at hle
  have hYne : (I.W.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hx]
    omega
  have hc := hI.cuts _ (erase_subset _ _) hYne (ne_W_of_not_mem hx hxY)
  simp only [d] at hd hc
  rcases hc with h | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
end ThreeFlow.Inst

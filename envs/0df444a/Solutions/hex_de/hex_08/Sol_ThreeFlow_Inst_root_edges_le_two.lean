-- Prove2me | solution 1 for ThreeFlow.Inst.root_edges_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:39.742465+00:00
-- url     : https://prove2.me/submissions/7bd19755-5c9f-4c32-a6b9-cac8daded999

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_cb.hex_63.Thm_ThreeFlow_rootOK_cutOK_contra
public import Theorems.hex_45.hex_55.Thm_ThreeFlow_Inst_d_W
public import Theorems.hex_fc.hex_d3.Thm_ThreeFlow_Inst_bs_W
public import Theorems.hex_20.hex_63.Thm_ThreeFlow_Inst_ebtw_le_of_filter
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_bc.hex_f6.Thm_ThreeFlow_cut_card_insert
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
theorem _root_.solution (hI : I.Good) (hW2 : 2 ≤ I.W.card) {u : V} (hu : u ∈ I.W)
    (h4 : I.d {u} = 4) (hβ : I.β u = 0) :
    ((I.M.cut {u}).filter fun e => other I.M u e = I.z).card ≤ 2 := by
  by_contra hcon
  push Not at hcon
  set Y := I.W.erase u
  have huY : u ∉ Y := notMem_erase u _
  have hins := cut_card_insert I.M Y huY
  rw [insert_erase hu] at hins
  have hle := ebtw_le_of_filter I.M huY ((I.M.cut {u}).filter fun e => ¬ other I.M u e = I.z)
    (fun e he hY => mem_filter.mpr ⟨he, fun h => (mem_W.mp (mem_of_mem_erase (h ▸ hY))).1 rfl⟩)
  have hsplit := card_filter_add_card_filter_not (s := I.M.cut {u})
    (fun e => other I.M u e = I.z)
  have hYne : Y.Nonempty := by
    rw [← card_pos, card_erase_of_mem hu]
    omega
  have hcut := hI.cuts Y (erase_subset _ _) hYne (fun h => huY (h ▸ hu))
  have hbs : I.bs Y = -I.β I.z := by
    have := bs_W hI
    simp only [bs, Y] at this ⊢
    rw [← this, ← sum_erase_add _ _ hu, hβ, add_zero]
  rw [hbs] at hcut
  have hdW := d_W hI
  simp only [d] at hcut hdW h4 hsplit
  rw [hdW, h4] at hins
  exact rootOK_cutOK_contra hI.root hcut (t := ebtw I.M {u} Y) (by simp only [d]; omega)
    (by omega)
end ThreeFlow.Inst

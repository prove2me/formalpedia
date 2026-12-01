-- Prove2me | solution 1 for ThreeFlow.Inst.six_misses_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:40:05.422193+00:00
-- url     : https://prove2.me/submissions/d33cbc91-5b35-4064-ac37-2e448f170f1d

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Theorems.hex_9e.hex_4d.Thm_ThreeFlow_ebtw_single_eq
public import Theorems.hex_29.hex_5f.Thm_ThreeFlow_Inst_card_filter_eq_le_one
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_e1.hex_44.Thm_ThreeFlow_Inst_eq_singleton_of_card
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_bc.hex_f6.Thm_ThreeFlow_cut_card_insert
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other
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
variable (hI : I.Good) (hR : I.NoTight) (hdig : I.NoDigon) {x : V} (hx : x ∈ I.W)
  (hdx : I.d {x} = 6) (hβx : I.β x = -1) (hN : (wEdges I x).card = 5)
include hI hR hdig hx hdx hβx hN
namespace ThreeFlow.Inst
theorem _root_.solution {A : Finset V} (hAW : A ⊆ I.W) (hxA : x ∈ A) (h2 : 2 ≤ A.card)
    (hAne : A ≠ I.W) (hd : I.d A = 6) (hb : I.bs A = 0) :
    ((wEdges I x).filter fun e => other I.M x e ∉ A).card ≤ 1 := by
  set Y := A.erase x
  have hxY : x ∉ Y := notMem_erase x A
  have hins := cut_card_insert I.M Y hxY
  rw [insert_erase hxA] at hins
  have heb0 := ebtw_single_eq I.M hxY
  have heb := heb0
  have hYne : Y.Nonempty := by
    rw [← card_pos, card_erase_of_mem hxA]
    omega
  have hYW : Y ⊆ I.W := (erase_subset _ _).trans hAW
  have hYne' : Y ≠ I.W := fun h => hxY (h ▸ hx)
  have hbY : I.bs Y = 1 := by
    have : I.bs Y + I.β x = I.bs A := by
      simp only [bs, Y]
      exact sum_erase_add _ _ hxA
    rw [hβx, hb] at this
    linear_combination this
  -- the edges counted by `ebtw` are the non-root edges with other end in `A`
  have hfil : ((I.M.cut {x}).filter fun e => other I.M x e ∈ Y) =
      (wEdges I x).filter fun e => other I.M x e ∈ A := by
    ext e
    simp only [wEdges, mem_filter, Y, mem_erase]
    constructor
    · rintro ⟨he, hne, hA⟩
      exact ⟨⟨he, fun h => (mem_W.mp (hAW (h ▸ hA))).1 rfl⟩, hA⟩
    · rintro ⟨⟨he, -⟩, hA⟩
      exact ⟨he, (ends_other he).2, hA⟩
  rw [hfil] at heb
  have hsplit := card_filter_add_card_filter_not (s := wEdges I x)
    (fun e => other I.M x e ∈ A)
  simp only [d] at hdx hd
  rw [hd, hdx] at hins
  have hcY := hI.cuts Y hYW hYne hYne'
  rw [hbY] at hcY
  by_cases hc : 2 ≤ Y.card
  · have hr := hR Y hYW hc hYne'
    rw [hbY] at hr
    simp only [d] at hr hcY
    rcases hr with hr | ⟨-, hr⟩ | ⟨hr, -⟩
    · omega
    · exact absurd hr (by decide)
    · omega
  · obtain ⟨y, hy⟩ := hYne
    have hxy : x ≠ y := fun h => hxY (h ▸ hy)
    have hYy : Y = {y} := eq_singleton_of_card ⟨y, hy⟩ hc hy
    have hle : ebtw I.M {x} Y ≤ 1 := by
      rw [heb0, hYy]
      simpa using card_filter_eq_le_one hdig hx (hYW hy) hxy
    simp only [d] at hcY
    rcases hcY with h | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
end ThreeFlow.Inst

-- Prove2me | solution 1 for ThreeFlow.Inst.five_countX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:45:50.607202+00:00
-- url     : https://prove2.me/submissions/a1139258-9a46-45a1-8dfc-315ee17e4701

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_1d.hex_da.Thm_ThreeFlow_fine_ge
public import Theorems.hex_29.hex_36.Thm_ThreeFlow_Inst_not_mem_of_sub_erase
public import Theorems.hex_63.hex_8b.Thm_ThreeFlow_Inst_fine_of_erase
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_83.hex_48.Thm_ThreeFlow_cut_union_disjoint
public import Theorems.hex_80.hex_23.Thm_ThreeFlow_ebtw_sum_le_cut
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
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
include hR htype hx
namespace ThreeFlow.Inst
theorem _root_.solution {X B2 B3 B4 : Finset V} (hX6 : I.d X = 6) (hxX : 1 ≤ ebtw I.M X {x})
    (h2W : B2 ⊆ I.W.erase x) (h3W : B3 ⊆ I.W.erase x) (h4W : B4 ⊆ I.W.erase x)
    (hX2 : X ⊆ B2) (hX3 : X ⊆ B3) (hX4 : X ⊆ B4)
    (h23 : B2 ∩ B3 = X) (h24 : B2 ∩ B4 = X) (h34 : B3 ∩ B4 = X)
    (hd2 : I.d B2 = 7) (hd3 : I.d B3 = 7) (hd4 : I.d B4 = 7) : False := by
  have key : ∀ B : Finset V, B ⊆ I.W.erase x → X ⊆ B → I.d B = 7 →
      2 ≤ ebtw I.M X (B \ X) := by
    intro B hBW hXB hd
    have hc := cut_union_disjoint I.M (disjoint_sdiff : Disjoint X (B \ X))
    rw [union_sdiff_of_subset hXB] at hc
    have hne : (B \ X).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      rw [sdiff_eq_empty_iff_subset] at h
      rw [subset_antisymm h hXB] at hd
      omega
    have := fine_ge (fine_of_erase hR htype hx (sdiff_subset.trans hBW) hne)
    simp only [d] at hd hX6 this
    omega
  have hdis : ∀ B B' : Finset V, B ∩ B' = X → Disjoint (B \ X) (B' \ X) := by
    intro B B' h
    rw [disjoint_left]
    intro w hw hw'
    exact (mem_sdiff.mp hw).2 (h ▸ mem_inter.mpr ⟨(mem_sdiff.mp hw).1, (mem_sdiff.mp hw').1⟩)
  have hxB : ∀ B : Finset V, B ⊆ I.W.erase x → Disjoint ({x} : Finset V) (B \ X) :=
    fun B hB => disjoint_singleton_left.mpr fun h => not_mem_of_sub_erase hB (mem_sdiff.mp h).1
  have hsum := ebtw_sum_le_cut I.M (X := X) (Y1 := {x}) (Y2 := B2 \ X) (Y3 := B3 \ X)
    (Y4 := B4 \ X) (disjoint_singleton_right.mpr (not_mem_of_sub_erase (hX2.trans h2W)))
    disjoint_sdiff disjoint_sdiff disjoint_sdiff (hxB B2 h2W) (hxB B3 h3W) (hxB B4 h4W)
    (hdis _ _ h23) (hdis _ _ h24) (hdis _ _ h34)
  have k2 := key B2 h2W hX2 hd2
  have k3 := key B3 h3W hX3 hd3
  have k4 := key B4 h4W hX4 hd4
  simp only [d] at hX6
  omega
end ThreeFlow.Inst

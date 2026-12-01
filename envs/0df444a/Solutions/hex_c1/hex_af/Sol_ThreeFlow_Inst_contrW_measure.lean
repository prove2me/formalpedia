-- Prove2me | solution 1 for ThreeFlow.Inst.contrW_measure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:14:45.7905+00:00
-- url     : https://prove2.me/submissions/a0752f69-c9c7-440e-b535-51cfec5fc2bd

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_8a.hex_a6.Thm_ThreeFlow_contrM_act_subset
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_55.hex_e9.Thm_ThreeFlow_Inst_contrW_cut_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W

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
theorem _root_.solution (hI : I.Good) (ha : a ∈ A) (hAW : A ⊆ I.W) (h2 : 2 ≤ A.card) :
    (I.contrW A a).measure < I.measure := by
  have hAS : A ⊆ I.S := fun v hv => (mem_W.mp (hAW hv)).2
  have h1 : (I.contrW A a).S.card ≤ I.S.card - A.card + 1 := by
    simp only [contrW]
    refine (card_insert_le _ _).trans ?_
    rw [card_sdiff_of_subset hAS]
  have h3 : (I.contrW A a).M.act.card ≤ I.M.act.card := card_le_card (contrM_act_subset I.M)
  have h4 : (I.contrW A a).d {(I.contrW A a).z} = I.d {I.z} := by
    simp only [d, contrW_z]
    rw [contrW_cut_z ha hAW]
  have h5 := card_le_card hAS
  simp only [measure]
  rw [h4]
  omega
end ThreeFlow.Inst

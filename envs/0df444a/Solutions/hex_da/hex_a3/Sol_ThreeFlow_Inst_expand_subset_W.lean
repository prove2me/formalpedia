-- Prove2me | solution 1 for ThreeFlow.Inst.expand_subset_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:00.668686+00:00
-- url     : https://prove2.me/submissions/c0e597d8-f291-49b8-bc60-d07eab8ef444

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_30.hex_9e.Thm_ThreeFlow_Inst_mem_contrW_W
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
theorem _root_.solution (ha : a ∈ A) (hAW : A ⊆ I.W) {B : Finset V}
    (hB : B ⊆ (I.contrW A a).W) : expand A a B ⊆ I.W := by
  intro v hv
  simp only [expand] at hv
  split_ifs at hv with haB
  · rcases mem_union.mp hv with h | h
    · rcases (mem_contrW_W ha hAW).mp (hB h) with h' | h'
      · exact h' ▸ hAW ha
      · exact h'.1
    · exact hAW h
  · rcases (mem_contrW_W ha hAW).mp (hB hv) with h' | h'
    · exact absurd (h' ▸ hv) haB
    · exact h'.1
end ThreeFlow.Inst

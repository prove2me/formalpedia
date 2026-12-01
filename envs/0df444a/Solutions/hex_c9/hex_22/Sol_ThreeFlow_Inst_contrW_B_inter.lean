-- Prove2me | solution 1 for ThreeFlow.Inst.contrW_B_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:00.048586+00:00
-- url     : https://prove2.me/submissions/51acb1c8-4944-419d-a7f0-ea6744a1dfcb

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_30.hex_9e.Thm_ThreeFlow_Inst_mem_contrW_W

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
theorem _root_.solution (ha : a ∈ A) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ (I.contrW A a).W) :
    ∀ v ∈ B, v ∈ A → v = a := by
  intro v hv hvA
  rcases (mem_contrW_W ha hAW).mp (hB hv) with h | h
  · exact h
  · exact absurd hvA h.2
end ThreeFlow.Inst

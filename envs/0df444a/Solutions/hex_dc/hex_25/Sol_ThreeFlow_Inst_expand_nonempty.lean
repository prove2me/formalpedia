-- Prove2me | solution 1 for ThreeFlow.Inst.expand_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:12:12.613865+00:00
-- url     : https://prove2.me/submissions/0c426ab5-9740-4b15-88a6-8837be0be715

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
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
theorem _root_.solution {B : Finset V} (hne : B.Nonempty) : (expand A a B).Nonempty := by
  simp only [expand]
  split_ifs
  · exact hne.mono subset_union_left
  · exact hne
end ThreeFlow.Inst

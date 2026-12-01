-- Prove2me | solution 1 for ThreeFlow.PairData.chi_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:24:30.509534+00:00
-- url     : https://prove2.me/submissions/336407a1-0625-44d0-9cb5-f7b86db4fd0b

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_a6.hex_64.Thm_ThreeFlow_Ends_chi_eq
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b : V} {p q : E}
namespace ThreeFlow
namespace PairData
theorem _root_.solution (h : PairData M u p q a b) {A : Finset V} (huA : u ∉ A) :
    chi M A p + chi M A q = (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) := by
  rw [h.hp.chi_eq, h.hq.chi_eq]
  simp only [huA, false_and, true_and, false_or]
  split_ifs <;> simp_all
end PairData
end ThreeFlow

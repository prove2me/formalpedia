-- Prove2me | solution 1 for ThreeFlow.Ends.lift_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:31:33.867365+00:00
-- url     : https://prove2.me/submissions/23eb99d2-c5d4-4d59-a3b9-df94ba0076ab

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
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
variable {M : MG V E} {u a b x y : V} {p q e : E}
namespace ThreeFlow
namespace Ends
theorem _root_.solution (h : Ends M e x y) (hp : e ≠ p) (hq : e ≠ q) :
    Ends (liftPair M u p q b) e x y := by
  refine ⟨mem_erase.mpr ⟨hq, h.1⟩, ?_⟩
  simp only [liftPair, Function.update_of_ne hp]
  exact h.2
end Ends
end ThreeFlow

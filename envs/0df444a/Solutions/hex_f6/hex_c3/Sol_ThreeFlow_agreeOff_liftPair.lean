-- Prove2me | solution 1 for ThreeFlow.agreeOff_liftPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:22:38.921629+00:00
-- url     : https://prove2.me/submissions/306f1961-268c-4967-bd2d-4086d612bd01

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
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
theorem _root_.solution (M : MG V E) (u : V) (p q : E) (b : V) :
    AgreeOff M (liftPair M u p q b) {p, q} := by
  intro e he
  simp only [mem_insert, mem_singleton, not_or] at he
  simp [liftPair, Function.update_of_ne he.1, he.2]
end ThreeFlow

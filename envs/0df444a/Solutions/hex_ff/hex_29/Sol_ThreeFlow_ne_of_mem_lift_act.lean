-- Prove2me | solution 1 for ThreeFlow.ne_of_mem_lift_act
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:33.427189+00:00
-- url     : https://prove2.me/submissions/55266889-6fa3-41ac-b10e-b2be50cd1b93

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty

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
theorem _root_.solution (h : e ∈ (liftPair M u p q b).act) : e ≠ q := ne_of_mem_erase h
end ThreeFlow

-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_good
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:53:09.962967+00:00
-- url     : https://prove2.me/submissions/ea83439a-7ffe-426e-8594-a68579eaf429

module
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Definitions.hex_29.hex_29.Def_ThreeFlowLib_ThreeFlowMain
public import Theorems.hex_28.hex_25.Thm_ThreeFlow_Inst_solvable_step

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
open ThreeFlow.Inst
variable {V E : Type*} [Fintype V]
namespace ThreeFlow.Inst
theorem _root_.solution (I : Inst V E) (h : I.Good) : I.Solvable := by
  induction hm : I.measure using Nat.strong_induction_on generalizing I with
  | _ n ihn =>
    exact solvable_step (fun J hJ hlt => ihn _ (hm ▸ hlt) J hJ rfl) h
end ThreeFlow.Inst

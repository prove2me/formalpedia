-- Prove2me | solution 1 for ThreeFlow.Inst.neg_noTight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:48:04.570083+00:00
-- url     : https://prove2.me/submissions/021c511d-b329-44b9-a478-60cd5d278843

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Theorems.hex_ac.hex_f9.Thm_ThreeFlow_Inst_neg_bs
public import Theorems.hex_aa.hex_c7.Thm_ThreeFlow_Inst_roomy_neg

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
namespace ThreeFlow.Inst
theorem _root_.solution (hR : I.NoTight) : I.neg.NoTight := fun A hA h2 hne => by
  change Roomy (I.d A) (I.neg.bs A)
  rw [neg_bs, roomy_neg]
  exact hR A hA h2 hne
end ThreeFlow.Inst

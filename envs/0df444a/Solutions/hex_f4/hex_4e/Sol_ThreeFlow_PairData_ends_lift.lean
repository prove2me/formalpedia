-- Prove2me | solution 1 for ThreeFlow.PairData.ends_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:23:16.976764+00:00
-- url     : https://prove2.me/submissions/ccd823bb-18be-46bd-993f-288d9ea8c679

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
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
theorem _root_.solution (h : PairData M u p q a b) : Ends (liftPair M u p q b) p a b := by
  refine ⟨mem_erase.mpr ⟨h.hpq, h.hp.1⟩, ?_⟩
  simp only [liftPair, Function.update_self]
  rcases h.hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    simp [h1, h2, Ne.symm h.hua]
  · left
    simp [h1, h2, Ne.symm h.hua]
end PairData
end ThreeFlow

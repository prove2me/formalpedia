-- Prove2me | solution 1 for ThreeFlow.Inst.EdgeUV.kappa_u_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:19:24.630746+00:00
-- url     : https://prove2.me/submissions/a0cf57b8-f60d-4c2c-b8cc-a8fdd7df1f8d

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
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
open ThreeFlow.Inst
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}
namespace ThreeFlow.Inst
namespace EdgeUV
theorem _root_.solution (h : EdgeUV I e u v) (hs : s ≠ 0) : kappa I.M (fun _ => s) u e ≠ 0 := by
  rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [kappa, h.act, h1, h2, h.ne, h.ne.symm, hs]
end EdgeUV
end ThreeFlow.Inst

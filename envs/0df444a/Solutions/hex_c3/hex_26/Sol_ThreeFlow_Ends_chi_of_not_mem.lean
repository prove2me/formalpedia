-- Prove2me | solution 1 for ThreeFlow.Ends.chi_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:36:27.5243+00:00
-- url     : https://prove2.me/submissions/711abf26-8679-46f7-b21c-73e4873bf714

module
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Theorems.hex_a6.hex_64.Thm_ThreeFlow_Ends_chi_eq
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
attribute [local simp] ThreeFlow.Inst.forty_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
namespace Ends
theorem _root_.solution {M : MG V E} {e : E} {a b : V} (h : Ends M e a b) {A : Finset V}
    (ha : a ∉ A) : chi M A e = if b ∈ A then 1 else 0 := by
  rw [h.chi_eq]
  simp [ha]
end Ends
end ThreeFlow

-- Prove2me | solution 1 for ThreeFlow.rootOK_cutOK_contra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:32:36.858839+00:00
-- url     : https://prove2.me/submissions/47694d91-89b3-4331-8475-5ed53501258d

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z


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
theorem _root_.solution {d d' t : ℕ} {b : ZMod 3} (h : RootOK d b) (h' : CutOK d' (-b))
    (hd : d' + 4 = d + 2 * t) (ht : t ≤ 1) : False := by
  unfold RootOK at h
  unfold CutOK at h'
  rcases h with h | ⟨rfl, hb⟩ | ⟨rfl, rfl⟩ <;> rcases h' with h' | ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ <;>
    first | omega | simp_all
end ThreeFlow

-- Prove2me | solution 1 for ThreeFlow.ends_other
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:32:32.702659+00:00
-- url     : https://prove2.me/submissions/0642113b-1d08-4a4c-be90-9231b29ca190

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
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
theorem _root_.solution {M : MG V E} {u : V} {e : E} (he : e ∈ M.cut {u}) :
    Ends M e u (other M u e) ∧ other M u e ≠ u := by
  rw [MG.mem_cut] at he
  obtain ⟨ha, h⟩ := he
  simp only [mem_singleton] at h
  unfold other
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1]
    exact ⟨⟨ha, Or.inl ⟨h1, rfl⟩⟩, h2⟩
  · rw [if_neg h1]
    exact ⟨⟨ha, Or.inr ⟨rfl, h2⟩⟩, h1⟩
end ThreeFlow

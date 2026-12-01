-- Prove2me | solution 1 for ThreeFlow.ltwz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:54:04.269599+00:00
-- url     : https://prove2.me/submissions/9f5720c8-5879-402d-af14-903d0e54b69b

module
public import Definitions.hex_29.hex_29.Def_ThreeFlowLib_ThreeFlowMain
public import Definitions.hex_2a.hex_8f.Def_ThreeFlowLib_ThreeFlowLTWZ
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_db.hex_85.Thm_ThreeFlow_Inst_solvable_of_good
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
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution (V E : Type*) [Fintype V] [DecidableEq V] : LTWZ V E := by
  intro M β z D hsum hDne hDbd hroot hcut
  let I : Inst V E := ⟨M, univ, z, β, D⟩
  have hI : I.Good := by
    refine ⟨mem_univ _, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun v hv => absurd (mem_univ v) hv,
      hsum, hDne, hDbd, hroot, fun A hA hne hW => ?_⟩
    have hzA : z ∉ A := fun h => by simpa [Inst.W, I] using hA h
    refine hcut A hzA hne fun hfull => hW ?_
    ext v
    simp only [Inst.W, I, mem_erase, mem_univ, and_true]
    constructor
    · intro hv h
      exact hzA (h ▸ hv)
    · intro hv
      have : v ∈ insert z A := hfull ▸ mem_univ v
      rcases mem_insert.mp this with h | h
      · exact absurd h hv
      · exact h
  exact Inst.solvable_of_good I hI
end ThreeFlow

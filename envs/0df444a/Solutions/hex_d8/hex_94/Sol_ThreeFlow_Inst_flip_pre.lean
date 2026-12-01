-- Prove2me | solution 1 for ThreeFlow.Inst.flip_pre
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:34:45.587342+00:00
-- url     : https://prove2.me/submissions/17afefdc-722d-476a-a0bb-b4a5153cd4a8

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_88.hex_37.Thm_P2M_ThreeFlow_Inst_flip___b6a47d8792f4
public import Theorems.hex_49.hex_5a.Thm_ThreeFlow_Inst_flip_D
public import Theorems.hex_df.hex_74.Thm_ThreeFlow_Inst_zmod3_three
public import Theorems.hex_54.hex_d3.Thm_P2M_ThreeFlow_bd_update__889dee6f8f4a
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_ca.hex_78.Thm_ThreeFlow_kappa_eq_mul
public import Theorems.hex_7f.hex_47.Thm_ThreeFlow_kappa_eq_zero_of_not_mem
public import Theorems.hex_8d.hex_f4.Thm_ThreeFlow_sum_univ_kappa
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.forty_z


attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z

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
theorem _root_.solution (hI : I.Pre) {e : E} (he : e ∈ I.M.cut {I.z}) : (I.flip e).Pre := by
  refine ⟨hI.z_mem, hI.ends, fun v hv => ?_, ?_, fun e' he' => ?_, ?_⟩
  · rw [flip_β, hI.β_out v hv, kappa_eq_zero_of_not_mem hI.ends hv, add_zero]
  · simp only [flip_β, sum_add_distrib, hI.sum_β, sum_univ_kappa, add_zero]
  · rw [flip_D]
    by_cases h : e' = e
    · subst h
      simpa using hI.D_ne e' he
    · rw [Function.update_of_ne h]
      exact hI.D_ne e' he'
  · change I.M.bd (Function.update I.D e (-I.D e)) I.z = I.β I.z + kappa I.M I.D I.z e
    rw [bd_update', hI.D_bd, kappa_eq_mul I.M I.D I.z e]
    linear_combination (-(kappa I.M (fun _ => 1) I.z e * I.D e)) * zmod3_three 1
end ThreeFlow.Inst

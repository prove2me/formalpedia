-- Prove2me | solution 1 for ThreeFlow.Inst.kappa_root_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:10:35.02121+00:00
-- url     : https://prove2.me/submissions/a649bc94-c6e8-41ab-99eb-da6b88fb1ea3

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_01.hex_88.Thm_ThreeFlow_kappa_of_not_crosses
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val
public import Theorems.hex_eb.hex_4e.Thm_ThreeFlow_mem_cut_iff_crosses


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution {I : Inst V E} {e : E} {s : ZMod 3} (hsD : e ∈ I.M.cut {I.z} → s = I.D e) :
    kappa I.M I.D I.z e = kappa I.M (fun _ => s) I.z e := by
  by_cases hc : Crosses I.M {I.z} e
  · exact kappa_congr_val (hsD (mem_cut_iff_crosses.mpr hc)).symm
  · rw [kappa_of_not_crosses hc, kappa_of_not_crosses hc]
end ThreeFlow.Inst

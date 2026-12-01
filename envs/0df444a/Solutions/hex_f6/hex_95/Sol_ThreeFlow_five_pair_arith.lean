-- Prove2me | solution 1 for ThreeFlow.five_pair_arith
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:43:34.428703+00:00
-- url     : https://prove2.me/submissions/2f27eef4-60bb-41f7-8325-8faf689d88da

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_84.hex_ef.Thm_ThreeFlow_zmod3_cases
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
namespace ThreeFlow
theorem _root_.solution {dB dB' dZ dY e : ℕ} {bB bB' bZ bY : ZMod 3}
    (h : dB + dB' = dZ + dY + 2 * e) (hb : bB + bB' = bZ + bY) (hB : DangV dB bB)
    (hB' : DangV dB' bB') (hZ : Fine dZ bZ) (hYF : Fine dY bY) (hY7 : ¬ (dY = 7 ∧ bY = -1))
    (hY : ∃ D' t : ℕ, D' + 2 * t = 5 + dY ∧ 3 ≤ t ∧ Roomy D' (bY + 1)) :
    (dZ = 6 ∧ bZ = 0 ∧ dB = 7 ∧ dB' = 7) ∨ dZ = 5 := by
  unfold DangV at hB hB'
  unfold Fine Roomy at hZ hYF
  unfold Roomy at hY
  rcases zmod3_cases bB with rfl | rfl | rfl <;> rcases zmod3_cases bB' with rfl | rfl | rfl <;>
    rcases zmod3_cases bZ with rfl | rfl | rfl <;> rcases zmod3_cases bY with rfl | rfl | rfl <;>
    simp (config := {decide := true}) at hb hB hB' hZ hY hYF hY7 ⊢ <;> omega
end ThreeFlow

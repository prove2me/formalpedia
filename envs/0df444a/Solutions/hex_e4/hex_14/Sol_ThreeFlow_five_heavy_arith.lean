-- Prove2me | solution 1 for ThreeFlow.five_heavy_arith
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:43:29.769485+00:00
-- url     : https://prove2.me/submissions/8caf4610-52f2-4340-b1ac-96f159356c79

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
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
namespace ThreeFlow
theorem _root_.solution {dS dR e : ℕ} {bS bR : ZMod 3} (h : dS + 2 * e = 5 + dR)
    (hb : bS = 1 + bR) (hS : DangV dS bS) (hR : Fine dR bR) : 3 ≤ e := by
  unfold DangV at hS
  unfold Fine Roomy at hR
  subst hb
  rcases hS with ⟨h1, hb⟩ | ⟨h1, hb⟩ <;>
    rcases hR with (hR | ⟨hR, hb'⟩ | ⟨hR, hb'⟩) | ⟨hR, hb'⟩ | ⟨hR, hb'⟩ <;>
    first | omega | simp_all (config := {decide := true})
end ThreeFlow

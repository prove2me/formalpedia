-- Prove2me | Theorems.hex_46.hex_a1.Thm_P2M_ThreeFlow_Inst_EdgeUV_mem_cut_z__7d48234ebda4
-- name    : P2M_ThreeFlow_Inst_EdgeUV_mem_cut_z__7d48234ebda4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:19:13.887579+00:00
-- url     : https://prove2.me/theorems/46a12a63-a7c6-526c-bd6e-599882381734
-- title:
--   P2 M Three Flow Inst Edge UV mem cut z  7d48234ebda4: P2 M Three Flow Inst Edge UV mem cut z  7d48234ebda4
-- statement:
--   The P2 M Three Flow Inst Edge UV mem cut z  7d48234ebda4 construction uses the P2 M Three Flow Inst Edge UV mem cut z  7d48234ebda4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L130-L133
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L130-L133

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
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

theorem P2M_ThreeFlow_Inst_EdgeUV_mem_cut_z__7d48234ebda4 (h : EdgeUV I e u v) : e ∈ (moveEnd I.M e u I.z).cut {I.z} := by sorry

alias «ThreeFlow».«Inst».«EdgeUV».«mem_cut_z'» := P2M_ThreeFlow_Inst_EdgeUV_mem_cut_z__7d48234ebda4

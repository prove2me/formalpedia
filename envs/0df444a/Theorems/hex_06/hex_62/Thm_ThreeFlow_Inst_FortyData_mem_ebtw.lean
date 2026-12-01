-- Prove2me | Theorems.hex_06.hex_62.Thm_ThreeFlow_Inst_FortyData_mem_ebtw
-- name    : ThreeFlow.Inst.FortyData.mem_ebtw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:55.923012+00:00
-- url     : https://prove2.me/theorems/066258a0-f6d9-5bc6-a723-40ecd1daf137
-- title:
--   Forty Data: mem ebtw
-- statement:
--   The Forty Data construction uses the mem ebtw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L198-L206
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L198-L206

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
open ThreeFlow.Inst.FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF

theorem ThreeFlow.Inst.FortyData.mem_ebtw {e : E} {x : V} (h : Ends I.M e u x) {B : Finset V} (hx : x ∈ B) :
    e ∈ I.M.act.filter fun e => (I.M.src e ∈ ({u} : Finset V) ∧ I.M.tgt e ∈ B) ∨
      (I.M.src e ∈ B ∧ I.M.tgt e ∈ ({u} : Finset V)) := by sorry

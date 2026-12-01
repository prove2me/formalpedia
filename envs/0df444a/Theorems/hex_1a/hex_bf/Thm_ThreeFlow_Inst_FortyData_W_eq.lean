-- Prove2me | Theorems.hex_1a.hex_bf.Thm_ThreeFlow_Inst_FortyData_W_eq
-- name    : ThreeFlow.Inst.FortyData.W_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:01.95001+00:00
-- url     : https://prove2.me/theorems/1abf80d7-b116-5592-9b3a-4fe12c8eef24
-- title:
--   Forty Data: W eq
-- statement:
--   The Forty Data construction uses the W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L161-L163
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L161-L163

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_66.hex_65.Thm_ThreeFlow_Inst_W_eq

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

theorem ThreeFlow.Inst.FortyData.W_eq : (I.forty u p1 q1 b1 p2 q2 b2).W = I.W.erase u := by sorry

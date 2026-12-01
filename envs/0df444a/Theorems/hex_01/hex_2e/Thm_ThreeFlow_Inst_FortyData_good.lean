-- Prove2me | Theorems.hex_01.hex_2e.Thm_ThreeFlow_Inst_FortyData_good
-- name    : ThreeFlow.Inst.FortyData.good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:17.58613+00:00
-- url     : https://prove2.me/theorems/012e2300-702f-565e-bd37-9d4b604569b8
-- title:
--   Forty Data: good
-- statement:
--   The Forty Data construction uses the good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L293-L353
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L293-L353

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_45.hex_2c.Thm_ThreeFlow_Inst_Pre_good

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

theorem ThreeFlow.Inst.FortyData.good (hI : I.Good) (hR : I.NoTight) (hloop : ∀ e ∈ I.M.act, I.M.src e ≠ I.M.tgt e)
    (h4 : I.d {u} = 4) (hβ : I.β u = 0) : (I.forty u p1 q1 b1 p2 q2 b2).Good := by sorry

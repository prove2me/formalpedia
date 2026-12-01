-- Prove2me | Theorems.hex_39.hex_d1.Thm_ThreeFlow_Inst_FortyData_ends_J
-- name    : ThreeFlow.Inst.FortyData.ends_J
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:06.127298+00:00
-- url     : https://prove2.me/theorems/39d1ae30-00ef-5af8-ad85-256e17d84b81
-- title:
--   Forty Data: ends J
-- statement:
--   The Forty Data construction uses the ends J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L249-L291
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L249-L291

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

theorem ThreeFlow.Inst.FortyData.ends_J (hI : I.Good) (hloop : ∀ e ∈ I.M.act, I.M.src e ≠ I.M.tgt e) {e : E}
    (he : e ∈ (I.forty u p1 q1 b1 p2 q2 b2).M.act) :
    (I.forty u p1 q1 b1 p2 q2 b2).M.src e ∈ I.S.erase u ∧
      (I.forty u p1 q1 b1 p2 q2 b2).M.tgt e ∈ I.S.erase u := by sorry

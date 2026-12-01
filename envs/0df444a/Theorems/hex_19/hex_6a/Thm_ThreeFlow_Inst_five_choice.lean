-- Prove2me | Theorems.hex_19.hex_6a.Thm_ThreeFlow_Inst_five_choice
-- name    : ThreeFlow.Inst.five_choice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:44:24.045515+00:00
-- url     : https://prove2.me/theorems/196ab26b-eefe-5eaf-9cf6-0f02249599b0
-- title:
--   Inst: five choice
-- statement:
--   Some two neighbours of `x` lie together in no dangerous set.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L499-L567
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L499-L567

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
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
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
include hI hR htype hx hdx hβx

theorem ThreeFlow.Inst.five_choice (hN : (wEdges I x).card = 4) (hdW : I.d I.W = 5) (hbW : I.bs I.W = 1) :
    ∃ q1 ∈ wEdges I x, ∃ q2 ∈ wEdges I x, q1 ≠ q2 ∧ ∀ B ⊆ I.W.erase x, other I.M x q1 ∈ B →
      other I.M x q2 ∈ B → B ≠ I.W.erase x →
        ¬ ((I.d B = 6 ∧ I.bs B = 0) ∨ (I.d B = 7 ∧ I.bs B = -1)) := by sorry

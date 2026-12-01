-- Prove2me | Theorems.hex_05.hex_e7.Thm_ThreeFlow_Inst_five_pair
-- name    : ThreeFlow.Inst.five_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:22.263947+00:00
-- url     : https://prove2.me/theorems/05e7461f-4105-5345-af9e-8fa170dc5963
-- title:
--   Inst: five pair
-- statement:
--   The Inst construction uses the five pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L265-L302
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L265-L302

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

theorem ThreeFlow.Inst.five_pair {B B' : Finset V} (hB : Dang I x B) (hB' : Dang I x B') {a : V} (haB : a ∈ B)
    (haB' : a ∈ B') (hU : B ∪ B' ≠ I.W.erase x)
    (hU7 : ¬ (I.d (B ∪ B') = 7 ∧ I.bs (B ∪ B') = -1)) (ht : 3 ≤ ebtw I.M {x} (B ∪ B')) :
    (2 ≤ (B ∩ B').card ∧ I.d (B ∩ B') = 6 ∧ I.bs (B ∩ B') = 0 ∧ I.d B = 7 ∧ I.d B' = 7) ∨
      (B ∩ B' = {a} ∧ I.d {a} = 5) := by sorry

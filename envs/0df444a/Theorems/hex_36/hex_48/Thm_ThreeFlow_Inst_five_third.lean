-- Prove2me | Theorems.hex_36.hex_48.Thm_ThreeFlow_Inst_five_third
-- name    : ThreeFlow.Inst.five_third
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:23.28723+00:00
-- url     : https://prove2.me/theorems/3648c82a-ad32-58b1-8b0a-1f8046fb0ffd
-- title:
--   Inst: five third
-- statement:
--   The Inst construction uses the five third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L305-L331
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L305-L331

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
include hR htype hx

theorem ThreeFlow.Inst.five_third {X B : Finset V} (hXW : X ⊆ I.W.erase x) (hX2 : 2 ≤ X.card) (hXd : I.d X = 6)
    (hXb : I.bs X = 0) (hB : Dang I x B) {a : V} (haX : a ∈ X) (haB : a ∈ B)
    (hU : X ∪ B ≠ I.W.erase x) (hmax : Dang I x (X ∪ B) → X ⊆ B) :
    X ⊆ B ∨ (X ∩ B = {a} ∧ I.d {a} = 5) := by sorry

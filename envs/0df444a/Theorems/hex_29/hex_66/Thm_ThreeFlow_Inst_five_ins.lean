-- Prove2me | Theorems.hex_29.hex_66.Thm_ThreeFlow_Inst_five_ins
-- name    : ThreeFlow.Inst.five_ins
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:44.876717+00:00
-- url     : https://prove2.me/theorems/296635cf-25da-503e-93a6-005bfb6ae142
-- title:
--   Inst: five ins
-- statement:
--   The Inst construction uses the five ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L133-L161
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L133-L161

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
include hR hx hdx hβx

theorem ThreeFlow.Inst.five_ins {Y : Finset V} (hYW : Y ⊆ I.W.erase x) (hY : Y.Nonempty)
    (hYne : Y ≠ I.W.erase x) :
    ∃ D' t : ℕ, D' + 2 * t = 5 + I.d Y ∧ t = ebtw I.M {x} Y ∧ Roomy D' (I.bs Y + 1) := by sorry

-- Prove2me | Theorems.hex_38.hex_b8.Thm_ThreeFlow_Inst_five_core
-- name    : ThreeFlow.Inst.five_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:37.771734+00:00
-- url     : https://prove2.me/theorems/38b8e903-42b7-569b-8b4d-4294b807401f
-- title:
--   Inst: five core
-- statement:
--   The Inst construction uses the five core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L383-L495
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L383-L495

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

theorem ThreeFlow.Inst.five_core (hW' : I.d (I.W.erase x) = 8 ∧ I.bs (I.W.erase x) = 0) {a1 a2 a3 a4 : V}
    (ha2 : a2 ∈ I.W.erase x) (ha3 : a3 ∈ I.W.erase x) (ha4 : a4 ∈ I.W.erase x)
    (hx1 : 1 ≤ ebtw I.M {x} {a1})
    (h4 : ∀ Y ⊆ I.W.erase x, a1 ∈ Y → a2 ∈ Y → a3 ∈ Y → a4 ∈ Y → 4 ≤ ebtw I.M {x} Y)
    (h3 : ∀ Y ⊆ I.W.erase x, a1 ∈ Y → ((a2 ∈ Y ∧ a3 ∈ Y) ∨ (a2 ∈ Y ∧ a4 ∈ Y) ∨
      (a3 ∈ Y ∧ a4 ∈ Y)) → 3 ≤ ebtw I.M {x} Y)
    {B2 B3 B4 : Finset V} (hB2 : Dang I x B2) (hB3 : Dang I x B3) (hB4 : Dang I x B4)
    (h12 : a1 ∈ B2) (h13 : a1 ∈ B3) (h14 : a1 ∈ B4) (h22 : a2 ∈ B2) (h33 : a3 ∈ B3)
    (h44 : a4 ∈ B4)
    (hm2 : ∀ B', Dang I x B' → B2 ⊆ B' → B' = B2) (hm3 : ∀ B', Dang I x B' → B3 ⊆ B' → B' = B3)
    (hm4 : ∀ B', Dang I x B' → B4 ⊆ B' → B' = B4) : False := by sorry

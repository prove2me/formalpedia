-- Prove2me | Theorems.hex_2c.hex_e5.Thm_ThreeFlow_Inst_exists_max_dang
-- name    : ThreeFlow.Inst.exists_max_dang
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:37.182771+00:00
-- url     : https://prove2.me/theorems/2ce5f705-f29d-5ad0-a66e-34c1c2ecba30
-- title:
--   Inst: exists max dang
-- statement:
--   The Inst construction uses the exists max dang property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L370-L380
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L370-L380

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

theorem ThreeFlow.Inst.exists_max_dang {a b : V} (h : ∃ B, Dang I x B ∧ a ∈ B ∧ b ∈ B) :
    ∃ B, Dang I x B ∧ a ∈ B ∧ b ∈ B ∧ ∀ B', Dang I x B' → B ⊆ B' → B' = B := by sorry

-- Prove2me | Theorems.hex_3c.hex_17.Thm_ThreeFlow_zmod3_two_flips
-- name    : ThreeFlow.zmod3_two_flips
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:13:38.166415+00:00
-- url     : https://prove2.me/theorems/3c17e988-7d8d-58cf-aea7-d45a992a5a70
-- title:
--   Three Flow: zmod3 two flips
-- statement:
--   The Three Flow construction uses the zmod3 two flips property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L59-L63
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L59-L63

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.zmod3_two_flips (s1 s2 t : ZMod 3) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) :
    ∃ x1 x2 : ZMod 3, (x1 = 1 ∨ x1 = -1) ∧ (x2 = 1 ∨ x2 = -1) ∧
      s1 * (x1 - 1) + s2 * (x2 - 1) = t := by sorry

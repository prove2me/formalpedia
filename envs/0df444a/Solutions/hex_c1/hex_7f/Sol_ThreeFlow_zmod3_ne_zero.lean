-- Prove2me | solution 1 for ThreeFlow.zmod3_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:02:48.133859+00:00
-- url     : https://prove2.me/submissions/52eec589-3cdc-41ab-9ee0-d3c188ac9a6c

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Theorems.hex_84.hex_ef.Thm_ThreeFlow_zmod3_cases

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {b : ZMod 3} (h : b ≠ 0) : b = 1 ∨ b = -1 := by
  rcases zmod3_cases b with h' | h' | h'
  · exact absurd h' h
  · exact Or.inl h'
  · exact Or.inr h'
end ThreeFlow

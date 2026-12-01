-- Prove2me | Theorems.hex_17.hex_8d.Thm_ThreeFlow_toMG_cut_none
-- name    : ThreeFlow.toMG_cut_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:59:58.297358+00:00
-- url     : https://prove2.me/theorems/178d5ebc-47a1-5c52-8510-9967170ad0b5
-- title:
--   Three Flow: to MG cut none
-- statement:
--   The Three Flow construction uses the to MG cut none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowBridge.lean#L51-L53
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowBridge.lean#L51-L53

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
public import Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V]

theorem ThreeFlow.toMG_cut_none : (toMG G).cut {none} = ∅ := by sorry

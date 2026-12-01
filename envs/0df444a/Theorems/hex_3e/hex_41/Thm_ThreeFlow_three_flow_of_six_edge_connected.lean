-- Prove2me | Theorems.hex_3e.hex_41.Thm_ThreeFlow_three_flow_of_six_edge_connected
-- name    : ThreeFlow.three_flow_of_six_edge_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:49:02.695947+00:00
-- url     : https://prove2.me/theorems/3e41235c-04cc-5178-871b-b6ad8a99ddb5
-- title:
--   Three Flow: three flow of six edge connected
-- statement:
--   **Lovász–Thomassen–Wu–Zhang (2013).** Every 6-edge-connected graph has a nowhere-zero
--   3-flow.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlow.lean#L42-L47
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlow.lean#L42-L47

module
public import Mathlib
public import Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge
public import Definitions.hex_2a.hex_8f.Def_ThreeFlowLib_ThreeFlowLTWZ
public import Definitions.hex_fa.hex_19.Def_ThreeFlowLib_ThreeFlow
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ThreeFlow
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ThreeFlow.three_flow_of_six_edge_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 6) :
    ∃ φ : G.Dart → ℤ, IsNowhereZeroFlow G 3 φ := by sorry

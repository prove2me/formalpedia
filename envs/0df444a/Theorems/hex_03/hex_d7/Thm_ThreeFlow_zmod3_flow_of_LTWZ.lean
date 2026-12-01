-- Prove2me | Theorems.hex_03.hex_d7.Thm_ThreeFlow_zmod3_flow_of_LTWZ
-- name    : ThreeFlow.zmod3_flow_of_LTWZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:00:02.176635+00:00
-- url     : https://prove2.me/theorems/03d7d8e4-c4fe-5e5d-92d9-ff36db831c99
-- title:
--   Three Flow: zmod3 flow of LTWZ
-- statement:
--   A `6`-edge-connected graph has a nowhere-zero `ℤ/3`-flow on its darts, assuming the LTWZ
--   theorem for the multigraph `(toMG G)`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowBridge.lean#L98-L129
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowBridge.lean#L98-L129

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

theorem ThreeFlow.zmod3_flow_of_LTWZ (hL : LTWZ (Option V) G.Dart) (hG : G.IsEdgeConnected 6) :
    ∃ φ : G.Dart → ZMod 3, (∀ d, φ d.symm = -φ d) ∧ (∀ d, φ d ≠ 0) ∧
      ∀ v, ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), φ d = 0 := by sorry

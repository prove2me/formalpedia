-- Prove2me | Theorems.hex_43.hex_07.Thm_ThreeFlow_fwd_symm_iff
-- name    : ThreeFlow.fwd_symm_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:59:59.242753+00:00
-- url     : https://prove2.me/theorems/43078ffe-20c4-5bd9-b713-91cbe878145f
-- title:
--   Three Flow: fwd symm iff
-- statement:
--   The Three Flow construction uses the fwd symm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowBridge.lean#L36-L42
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowBridge.lean#L36-L42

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
omit [DecidableEq V] [DecidableRel G.Adj]

theorem ThreeFlow.fwd_symm_iff (d : G.Dart) : fwd G d.symm ↔ ¬ fwd G d := by sorry

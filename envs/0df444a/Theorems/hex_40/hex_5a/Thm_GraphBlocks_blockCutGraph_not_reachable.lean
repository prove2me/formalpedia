-- Prove2me | Theorems.hex_40.hex_5a.Thm_GraphBlocks_blockCutGraph_not_reachable
-- name    : GraphBlocks.blockCutGraph_not_reachable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:56:43.955523+00:00
-- url     : https://prove2.me/theorems/405adbba-9991-5472-a19d-28d738ec3f4f
-- title:
--   Graph Blocks: block Cut Graph not reachable
-- statement:
--   Every edge of the block–cut graph is a bridge.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L517-L569
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L517-L569

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor

theorem GraphBlocks.blockCutGraph_not_reachable [Finite V] (B : {B : Set V // IsBlock G B})
    (c : {v : V // IsCutVertex G v}) (hcB : c.1 ∈ B.1) :
    ¬ ((blockCutGraph G).deleteEdges {s(Sum.inl B, Sum.inr c)}).Reachable
      (Sum.inl B) (Sum.inr c) := by sorry

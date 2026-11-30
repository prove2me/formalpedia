-- Prove2me | Theorems.hex_09.hex_8f.Thm_GraphBlocks_edge_out
-- name    : GraphBlocks.edge_out
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:50:24.734487+00:00
-- url     : https://prove2.me/theorems/098f4db6-c9bf-5499-ac5e-d5eda7e00169
-- title:
--   Graph Blocks: edge out
-- statement:
--   The Graph Blocks construction uses the edge out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L334-L340
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L334-L340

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
variable {G}

theorem GraphBlocks.edge_out {S B : Set V} (hB : SConn G B) {s0 y0 : V} (hs0 : s0 ∈ S) (hSB : S ⊆ B)
    (hy0 : y0 ∈ B) (hy0S : y0 ∉ S) : ∃ s ∈ S, ∃ y ∈ B, y ∉ S ∧ G.Adj s y := by sorry

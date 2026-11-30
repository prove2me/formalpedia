-- Prove2me | Theorems.hex_11.hex_7c.Thm_GraphBlocks_induce_reachable_iff
-- name    : GraphBlocks.induce_reachable_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:41:57.841521+00:00
-- url     : https://prove2.me/theorems/117c6bac-266b-578f-b73f-a5d8acb40635
-- title:
--   Graph Blocks: induce reachable iff
-- statement:
--   The Graph Blocks construction uses the induce reachable iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L97-L115
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L97-L115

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

theorem GraphBlocks.induce_reachable_iff {T : Set V} (x y : T) :
    (G.induce T).Reachable x y ↔ Relation.ReflTransGen (adjIn G T) x.1 y.1 := by sorry

-- Prove2me | Theorems.hex_3e.hex_07.Thm_GraphBlocks_exists_walk_of_rtg
-- name    : GraphBlocks.exists_walk_of_rtg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:42:08.79349+00:00
-- url     : https://prove2.me/theorems/3e079b09-e156-5c60-a9f7-9a2459b55582
-- title:
--   Graph Blocks: exists walk of rtg
-- statement:
--   The Graph Blocks construction uses the exists walk of rtg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L117-L128
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L117-L128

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

theorem GraphBlocks.exists_walk_of_rtg {U : Set V} {a b : V} (h : Relation.ReflTransGen (adjIn G U) a b)
    (ha : a ∈ U) : ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∈ U := by sorry

-- Prove2me | Theorems.hex_45.hex_b4.Thm_GraphBlocks_exists_block_aux
-- name    : GraphBlocks.exists_block_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:23:39.797444+00:00
-- url     : https://prove2.me/theorems/45b4efad-59c9-5008-8111-f066639ecf1c
-- title:
--   Graph Blocks: exists block aux
-- statement:
--   The Graph Blocks construction uses the exists block aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L277-L281
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L277-L281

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

theorem GraphBlocks.exists_block_aux [Finite V] {S : Set V} (hS : IsNonseparable G S) :
    ∃ B : Set V, IsBlock G B ∧ S ⊆ B := by sorry

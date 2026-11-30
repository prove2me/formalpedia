-- Prove2me | Theorems.hex_43.hex_f7.Thm_GraphBlocks_two_le_ncard_of_mem
-- name    : GraphBlocks.two_le_ncard_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:42:50.524818+00:00
-- url     : https://prove2.me/theorems/43f78b9f-ea0e-5419-8cc9-f3023545aec8
-- title:
--   Graph Blocks: two le ncard of mem
-- statement:
--   The Graph Blocks construction uses the two le ncard of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L181-L188
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L181-L188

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

theorem GraphBlocks.two_le_ncard_of_mem [Finite V] {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : 2 ≤ S.ncard := by sorry

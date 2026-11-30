-- Prove2me | Theorems.hex_1e.hex_f4.Thm_GraphBlocks_IsBlock_eq_of_two_le_inter
-- name    : GraphBlocks.IsBlock.eq_of_two_le_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:49:11.907203+00:00
-- url     : https://prove2.me/theorems/1ef432b7-2166-5093-aac9-212b0d4ed307
-- title:
--   Is Block: eq of two le inter
-- statement:
--   The Is Block construction uses the eq of two le inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L283-L286
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L283-L286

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

theorem GraphBlocks.IsBlock.eq_of_two_le_inter [Finite V] {B B' : Set V} (hB : IsBlock G B)
    (hB' : IsBlock G B') (h2 : 2 ≤ (B ∩ B').ncard) : B = B' := by sorry

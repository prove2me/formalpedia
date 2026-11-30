-- Prove2me | Theorems.hex_14.hex_19.Thm_GraphBlocks_not_rtg_of_blocks
-- name    : GraphBlocks.not_rtg_of_blocks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:30:00.441611+00:00
-- url     : https://prove2.me/theorems/14198209-497c-5531-a8ec-c9ff4faf9bcf
-- title:
--   Graph Blocks: not rtg of blocks
-- statement:
--   If `v` lies in two distinct blocks `B`, `B'`, then vertices of `B − v` and of `B' − v` are not
--   joined by a walk avoiding `v`.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L317-L332
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L317-L332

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

theorem GraphBlocks.not_rtg_of_blocks [Finite V] {B B' : Set V} (hB : IsBlock G B) (hB' : IsBlock G B')
    (hne : B ≠ B') {v a b : V} (hvB : v ∈ B) (hvB' : v ∈ B') (haB : a ∈ B) (hav : a ≠ v)
    (hbB' : b ∈ B') (hbv : b ≠ v) : ¬ Relation.ReflTransGen (adjIn G {v}ᶜ) a b := by sorry

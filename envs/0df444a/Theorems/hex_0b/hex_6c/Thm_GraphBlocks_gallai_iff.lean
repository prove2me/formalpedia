-- Prove2me | Theorems.hex_0b.hex_6c.Thm_GraphBlocks_gallai_iff
-- name    : GraphBlocks.gallai_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:36:42.411118+00:00
-- url     : https://prove2.me/theorems/0b6c80dd-854d-5ebe-b4fd-58c9acce3b8b
-- title:
--   Graph Blocks: gallai iff
-- statement:
--   Every block is complete or an odd cycle if and only if every vertex set with at least three
--   vertices that induces a 2-connected subgraph induces a complete graph or an odd cycle.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L598-L616
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L598-L616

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

theorem GraphBlocks.gallai_iff [Finite V] :
    (∀ B : Set V, IsBlock G B →
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∨
          ∃ n, Odd n ∧ Nonempty (G.induce B ≃g cycleGraph n)) ↔
      ¬ ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n) := by sorry

-- Prove2me | Theorems.hex_09.hex_86.Thm_BlockStructure_gallai_iff
-- name    : BlockStructure.gallai_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:39:25.827834+00:00
-- url     : https://prove2.me/theorems/0986dfbc-ad7c-5216-9ba0-9ddbeef7d3fc
-- title:
--   Block Structure: gallai iff
-- statement:
--   Every block is complete or an odd cycle if and only if every vertex set with at least three
--   vertices that induces a 2-connected subgraph induces a complete graph or an odd cycle.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L83-L90
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L83-L90

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_0b.hex_6c.Thm_GraphBlocks_gallai_iff

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)

theorem BlockStructure.gallai_iff [Finite V] :
    (∀ B : Set V, IsBlock G B →
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∨
          ∃ n, Odd n ∧ Nonempty (G.induce B ≃g cycleGraph n)) ↔
      ¬ ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n) := by sorry

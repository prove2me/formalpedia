-- Prove2me | solution 1 for BlockStructure.exists_unique_block_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:33:23.341658+00:00
-- url     : https://prove2.me/submissions/a6400ba8-dcaa-4a0d-88fc-3a3c2cd4ec67

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_6a.hex_c1.Thm_GraphBlocks_exists_unique_block_of_adj


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
namespace BlockStructure
theorem _root_.solution [Finite V] {u v : V} (h : G.Adj u v) :
    ∃! B : Set V, IsBlock G B ∧ u ∈ B ∧ v ∈ B :=
  GraphBlocks.exists_unique_block_of_adj G h
end BlockStructure

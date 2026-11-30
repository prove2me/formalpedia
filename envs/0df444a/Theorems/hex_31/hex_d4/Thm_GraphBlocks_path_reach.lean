-- Prove2me | Theorems.hex_31.hex_d4.Thm_GraphBlocks_path_reach
-- name    : GraphBlocks.path_reach
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:42:43.948133+00:00
-- url     : https://prove2.me/theorems/31d45a71-b27a-5905-a484-c1e1cb61bc5d
-- title:
--   Graph Blocks: path reach
-- statement:
--   Removing a vertex `x` from a path leaves every remaining vertex joined to one of the two
--   endpoints.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L144-L169
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L144-L169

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

theorem GraphBlocks.path_reach {U : Set V} (x : V) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hU : ∀ z ∈ p.support, z ≠ x → z ∈ U) :
    ∀ y ∈ p.support, y ≠ x → Relation.ReflTransGen (adjIn G U) y a ∨
      Relation.ReflTransGen (adjIn G U) y b := by sorry

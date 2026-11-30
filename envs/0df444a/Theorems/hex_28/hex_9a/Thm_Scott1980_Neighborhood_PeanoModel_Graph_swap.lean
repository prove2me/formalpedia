-- Prove2me | Theorems.hex_28.hex_9a.Thm_Scott1980_Neighborhood_PeanoModel_Graph_swap
-- name    : Scott1980.Neighborhood.PeanoModel.Graph.swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:16:16.474978+00:00
-- url     : https://prove2.me/theorems/289ab644-baf0-42f0-8c0c-9b9c55c74362
-- title:
--   Graph: swap
-- statement:
--   The construction is symmetric in the two models: `Graph P Q m n` swaps to `Graph Q P n m`.
--   (This is why the relation is one-one in *both* directions, as Scott notes: "the rôles of `N` and
--   `M` are completely symmetric".)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L83-L87
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L83-L87

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}

theorem Scott1980.Neighborhood.PeanoModel.Graph.swap {P : PeanoModel M} {Q : PeanoModel N} {m : M} {n : N}
    (h : Graph P Q m n) : Graph Q P n m := by sorry

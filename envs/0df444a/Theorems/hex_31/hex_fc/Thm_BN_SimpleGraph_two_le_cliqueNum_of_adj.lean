-- Prove2me | Theorems.hex_31.hex_fc.Thm_BN_SimpleGraph_two_le_cliqueNum_of_adj
-- name    : BN.SimpleGraph.two_le_cliqueNum_of_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:27.772258+00:00
-- url     : https://prove2.me/theorems/31fc0488-4e9d-56eb-b084-f87d528d9bdd
-- title:
--   Simple Graph: two le clique Num of adj
-- statement:
--   The endpoints of an edge give a two-vertex clique.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L44-L50
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L44-L50

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
set_option autoImplicit true
open BN
variable {V : Type*}
open BN.SimpleGraph
variable [Finite V]

theorem BN.SimpleGraph.two_le_cliqueNum_of_adj (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) :
    2 ≤ G.cliqueNum := by sorry

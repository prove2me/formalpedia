-- Prove2me | Theorems.hex_37.hex_a0.Thm_BN_adjMatrix_quadratic_eq_sum_sq_sub_of_isClique
-- name    : BN.adjMatrix_quadratic_eq_sum_sq_sub_of_isClique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:39:11.857533+00:00
-- url     : https://prove2.me/theorems/37a0a8fe-61ee-5a22-974c-c8ecbe0a43ec
-- title:
--   BN: adj Matrix quadratic eq sum sq sub of is Clique
-- statement:
--   **MS04.** On a clique the adjacency quadratic is `(∑ y)² - ∑ y²`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L311-L349
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L311-L349

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem BN.adjMatrix_quadratic_eq_sum_sq_sub_of_isClique
    {s : Set V} (hs : G.IsClique s) {y : V → ℝ}
    (hsupp : ∀ v, y v ≠ 0 → v ∈ s) :
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ y = (∑ i, y i) ^ 2 - ∑ i, y i ^ 2 := by sorry

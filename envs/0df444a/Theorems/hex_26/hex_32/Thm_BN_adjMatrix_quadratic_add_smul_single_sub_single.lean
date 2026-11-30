-- Prove2me | Theorems.hex_26.hex_32.Thm_BN_adjMatrix_quadratic_add_smul_single_sub_single
-- name    : BN.adjMatrix_quadratic_add_smul_single_sub_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:54.373912+00:00
-- url     : https://prove2.me/theorems/26326adf-78ae-4e82-add1-f0059e1ee942
-- title:
--   BN: adj Matrix quadratic add smul single sub single
-- statement:
--   **MS02.** Along a nonedge the adjacency quadratic is affine in the
--   transfer parameter `t`. The inequalities keep the perturbation
--   nonnegative and are used in MS03.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L158-L194
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L158-L194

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

theorem BN.adjMatrix_quadratic_add_smul_single_sub_single
    {i j : V} (hij : ¬ G.Adj i j) (hne : i ≠ j) (y : V → ℝ) (t : ℝ)
    (hti : 0 ≤ y i + t) (htj : 0 ≤ y j - t) :
    (y + t • (e i - e j)) ⬝ᵥ G.adjMatrix ℝ *ᵥ (y + t • (e i - e j)) =
      y ⬝ᵥ G.adjMatrix ℝ *ᵥ y +
        2 * t * ((G.adjMatrix ℝ *ᵥ y) i - (G.adjMatrix ℝ *ᵥ y) j) := by sorry

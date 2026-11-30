-- Prove2me | Theorems.hex_43.hex_11.Thm_BN_exists_isMaxOn_adjMatrix_quadratic_isClique_support
-- name    : BN.exists_isMaxOn_adjMatrix_quadratic_isClique_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:50.346833+00:00
-- url     : https://prove2.me/theorems/4311bb96-9d9f-5c7d-8f3c-5f92e9320b2f
-- title:
--   BN: exists is Max On adj Matrix quadratic is Clique support
-- statement:
--   **MS03.** The adjacency quadratic attains its maximum on the simplex, and
--   some maximizer is supported on a clique.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L209-L306
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L209-L306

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

theorem BN.exists_isMaxOn_adjMatrix_quadratic_isClique_support [Nonempty V] :
    ∃ y, y ∈ stdSimplex ℝ V ∧
      IsMaxOn (fun y : V → ℝ => y ⬝ᵥ G.adjMatrix ℝ *ᵥ y) (stdSimplex ℝ V) y ∧
      G.IsClique {v | y v ≠ 0} := by sorry

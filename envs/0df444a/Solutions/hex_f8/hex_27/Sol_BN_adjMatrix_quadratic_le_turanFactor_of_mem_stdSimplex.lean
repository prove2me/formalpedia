-- Prove2me | solution 1 for BN.adjMatrix_quadratic_le_turanFactor_of_mem_stdSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:58:41.42311+00:00
-- url     : https://prove2.me/submissions/950648ea-455e-4f07-93b3-1f9a94729572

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
import Theorems.hex_43.hex_11.Thm_BN_exists_isMaxOn_adjMatrix_quadratic_isClique_support
import Theorems.hex_8f.hex_78.Thm_BN_adjMatrix_quadratic_le_turanFactor_of_isClique_support

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution
    [Nonempty V] {y : V → ℝ} (hy : y ∈ stdSimplex ℝ V) :
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ y ≤ turanFactor G := by
  obtain ⟨z, hz, hmax, hc⟩ := exists_isMaxOn_adjMatrix_quadratic_isClique_support (G := G)
  exact (hmax hy).trans (adjMatrix_quadratic_le_turanFactor_of_isClique_support hz hc)
end BN

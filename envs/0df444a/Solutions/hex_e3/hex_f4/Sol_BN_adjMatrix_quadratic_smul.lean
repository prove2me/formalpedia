-- Prove2me | solution 1 for BN.adjMatrix_quadratic_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:22.053507+00:00
-- url     : https://prove2.me/submissions/5ae91bc0-b7c2-4f44-a3b8-e7da82977f7f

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
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V]
namespace BN
theorem _root_.solution (c : ℝ) (y : V → ℝ) :
    (c • y) ⬝ᵥ G.adjMatrix ℝ *ᵥ (c • y) =
      c ^ 2 * (y ⬝ᵥ G.adjMatrix ℝ *ᵥ y) := by
  simp [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two, mul_assoc]
end BN

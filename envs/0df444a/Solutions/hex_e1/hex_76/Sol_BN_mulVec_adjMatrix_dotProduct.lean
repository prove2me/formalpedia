-- Prove2me | solution 1 for BN.mulVec_adjMatrix_dotProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:19:11.237258+00:00
-- url     : https://prove2.me/submissions/74bd89fb-c5d0-41fd-b02b-92b760d9a67f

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
omit [DecidableEq V]
namespace BN
theorem _root_.solution (y : V → ℝ) :
    mulVec (G.adjMatrix ℝ) y ⬝ᵥ y =
      ∑ i, ∑ j, (if G.Adj i j then y i * y j else 0) := by
  rw [dotProduct_comm]
  exact G.dotProduct_mulVec_adjMatrix y y
end BN

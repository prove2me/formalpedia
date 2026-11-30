-- Prove2me | solution 1 for BN.adjMatrix_quadratic_e_sub_e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:23.333123+00:00
-- url     : https://prove2.me/submissions/7501eab3-c3d3-42c6-bc53-32883e174cf4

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
namespace BN
theorem _root_.solution {i j : V} (hij : ¬ G.Adj i j) (_hne : i ≠ j) :
    (e i - e j) ⬝ᵥ G.adjMatrix ℝ *ᵥ (e i - e j) = 0 := by
  have hji : ¬ G.Adj j i := fun h => hij h.symm
  have hvec : G.adjMatrix ℝ *ᵥ (e i - e j) =
      (G.adjMatrix ℝ *ᵥ e i - G.adjMatrix ℝ *ᵥ e j) := mulVec_sub _ _ _
  rw [hvec, sub_dotProduct]
  have hi :
      e i ⬝ᵥ (G.adjMatrix ℝ *ᵥ e i - G.adjMatrix ℝ *ᵥ e j) =
        (G.adjMatrix ℝ *ᵥ e i) i - (G.adjMatrix ℝ *ᵥ e j) i := by
    rw [dotProduct_sub]
    simp [e, single_dotProduct]
  have hj :
      e j ⬝ᵥ (G.adjMatrix ℝ *ᵥ e i - G.adjMatrix ℝ *ᵥ e j) =
        (G.adjMatrix ℝ *ᵥ e i) j - (G.adjMatrix ℝ *ᵥ e j) j := by
    rw [dotProduct_sub]
    simp [e, single_dotProduct]
  have hcol (k l : V) : (G.adjMatrix ℝ *ᵥ e l) k = (G.adjMatrix ℝ) k l := by
    simp [e]
  rw [hi, hj]
  simp [hcol, hij, hji]
end BN

-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_bootstrapped_rational_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:52:21.189946+00:00
-- url     : https://prove2.me/submissions/d3ec0db4-0406-409c-941e-1e027b2937de

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Theorems.hex_aa.hex_b6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_bootstrapped_cluster_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj] :
    (tau G : ℚ) + (43315 / 1149087 : ℚ) * (cDelta G : ℚ) ≤
      (3062375 / 1149087 : ℚ) * (nu G : ℚ) ∧
    (tau G : ℚ) ≤ (3062375 / 1149087 : ℚ) * (nu G : ℚ) := by
  have hnat := tuza_bootstrapped_cluster_bound G
  have hq : (1149087 : ℚ) * (tau G : ℚ) + (43315 : ℚ) * (cDelta G : ℚ) ≤
      (3062375 : ℚ) * (nu G : ℚ) := by
    exact_mod_cast hnat
  have hc : (0 : ℚ) ≤ (cDelta G : ℚ) := Nat.cast_nonneg _
  constructor <;> linarith

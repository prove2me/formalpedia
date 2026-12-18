-- Prove2me | Theorems.hex_43.hex_31.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_bootstrapped_strictly_dominates_4949
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.tuza_bootstrapped_strictly_dominates_4949
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:44.351536+00:00
-- url     : https://prove2.me/theorems/4331eec3-cd1e-57b6-b7f2-852cf61a9e5f
-- title:
--   Strict Dominance of the Bootstrapped Cluster Bound over Theorem 1.1
-- statement:
--   Let $G$ be any finite simple undirected graph on a finite vertex type $V$ (with decidable equality and adjacency). In $\mathbb{Q}$, the upper bound on $\tau(G)$ from Corollary 1.2 is uniformly at most that of Theorem 1.1, and whenever $G$ contains at least one triangle ($1 \le \nu(G)$) it provides a valid upper bound on $\tau(G)$ that is strictly sharper:
--
--   $$\frac{3062375}{1149087}\,\nu(G) - \frac{43315}{1149087}\,c_\Delta(G) \le \frac{4949}{1857}\,\nu(G) - \frac{70}{1857}\,c_\Delta(G),$$
--
--   and when $1 \le \nu(G)$,
--
--   $$\tau(G) \le \frac{3062375}{1149087}\,\nu(G) - \frac{43315}{1149087}\,c_\Delta(G) < \frac{4949}{1857}\,\nu(G) - \frac{70}{1857}\,c_\Delta(G).$$
--
--   This theorem confirms that the tighter leading coefficient on $\nu(G)$ in Corollary 1.2 strictly outweighs the slightly smaller cluster coefficient on every graph containing a triangle.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 7 (Proof of Corollary 1.2) / TuzaMain.lean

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.tuza_bootstrapped_strictly_dominates_4949 (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((3062375 / 1149087 : ℚ) * (nu G : ℚ) - (43315 / 1149087 : ℚ) * (cDelta G : ℚ) ≤
      (4949 / 1857 : ℚ) * (nu G : ℚ) - (70 / 1857 : ℚ) * (cDelta G : ℚ)) ∧
    (1 ≤ nu G →
      (tau G : ℚ) ≤
        (3062375 / 1149087 : ℚ) * (nu G : ℚ) - (43315 / 1149087 : ℚ) * (cDelta G : ℚ) ∧
      (3062375 / 1149087 : ℚ) * (nu G : ℚ) - (43315 / 1149087 : ℚ) * (cDelta G : ℚ) <
        (4949 / 1857 : ℚ) * (nu G : ℚ) - (70 / 1857 : ℚ) * (cDelta G : ℚ)) := by sorry

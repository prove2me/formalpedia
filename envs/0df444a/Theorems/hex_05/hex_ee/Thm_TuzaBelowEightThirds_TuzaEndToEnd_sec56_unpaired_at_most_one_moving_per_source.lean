-- Prove2me | Theorems.hex_05.hex_ee.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_unpaired_at_most_one_moving_per_source
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_unpaired_at_most_one_moving_per_source
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:47.674067+00:00
-- url     : https://prove2.me/theorems/05ee1e25-38f1-5a8b-ad82-ff89dc4666be
-- title:
--   Each Unpaired Root Contains at Most One Moving Edge Per Toggled Source
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, let $R \in \mathrm{unpairedRoots}(O, A)$ be an unpaired root, and let $q \in T = Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}$ be any toggled source. Then $R$ shares at most one edge with the four blue moving edges (two gates and two free sides) of $q$:
--
--   $$
--   |E(R) \cap \mathrm{movingEdges}(q)| \le 1.
--   $$
--
--   This independence property guarantees that the moving edges inside any single unpaired root depend on distinct coordinates of the switch cube $\{0, 1\}^T$, which is why $Q_L^{\mathrm{root}}$ must be excluded from $T$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 5, Lemma 5.1 (TuzaSection56.lean)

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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_unpaired_at_most_one_moving_per_source {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G)
    {R q : Finset V} (hR : R ∈ unpairedRoots lt.O lt.A) (hq : q ∈ sec56_T lt) :
    (triEdges R ∩ sec56_movingEdges lt q).card ≤ 1 := by sorry

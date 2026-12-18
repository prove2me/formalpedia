-- Prove2me | Theorems.hex_44.hex_fd.Thm_TuzaBelowEightThirds_TuzaEndToEnd_inside_H_covered
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.inside_H_covered
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:57.76716+00:00
-- url     : https://prove2.me/theorems/44fdf2ae-3ea7-5862-b3ec-9f13ce77274e
-- title:
--   Every Triangle Inside H Is Covered by Initial, Zero-Free-Page, and Check Rules
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, and let $H = G - E(A)$. For every triangle $T$ of $H$ and every vertex two-coloring $c : V \to \{0, 1\}$, at least one edge of $T$ is fired by the concatenation of the initial rules $\mathcal{R}_{\mathrm{init}}$, the zero-free-page gate rules $\mathcal{R}_{\mathrm{zero}}$, and the check-triangle rules $\mathcal{R}_{\mathrm{check}}$:
--
--   $$
--   E(T) \cap \mathrm{firedEdges}(\mathcal{R}_{\mathrm{init}} \mathbin{\Vert} \mathcal{R}_{\mathrm{zero}} \mathbin{\Vert} \mathcal{R}_{\mathrm{check}}, c) \ne \varnothing.
--   $$
--
--   This completes the interior coverage half of the unified two-coloring transversal construction in Proposition 3.5.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2, Proposition 3.5 (TuzaSection34.lean)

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
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.inside_H_covered [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hTH : lt.H.IsNClique 3 T) (c : V → Bool) :
    ¬ Disjoint (triEdges T)
      (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++
        zeroFreePageGateRules G lt.O lt.A lt.P ++ checkRules lt) c) := by sorry

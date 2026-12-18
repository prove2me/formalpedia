-- Prove2me | Theorems.hex_1a.hex_cf.Thm_TuzaBelowEightThirds_TuzaEndToEnd_singletonHingeRules_weight
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.singletonHingeRules_weight
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:45.032847+00:00
-- url     : https://prove2.me/theorems/1acfce6c-410e-59e1-913f-48ab84f9ef31
-- title:
--   Scaled Weight Bound for Singleton-Group Private Hinge Rules
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$ with one-red source family $Q \subseteq P$, let $Q_L^{\mathrm{priv}}$ be the set of private sources in singleton greedy groups, and let $H_L$ be their set of distinct hinges. Writing $\mathrm{count}(r)$ for the number of vertex two-colorings $c : V \to \{0, 1\}$ on which a rule $r$ fires, the singleton-group hinge rule list $\mathcal{R}_{\mathrm{hinge}}$ satisfies
--
--   $$
--   8 \sum_{r \in \mathcal{R}_{\mathrm{hinge}}} \mathrm{count}(r) \le \bigl(|Q_L^{\mathrm{priv}}| + 2|H_L|\bigr)\,2^{|V|}.
--   $$
--
--   Equivalently, covering all one-gate check triangles of singleton-group private sources costs total weight at most $b + 2j$ (where $b = |Q_L^{\mathrm{priv}}|$ and $j = |H_L|$), contributing the $+b + 2j$ term in the contact weight bound of Proposition 3.5.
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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.singletonHingeRules_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    8 * ((singletonHingeRules lt).map ruleCount).sum ≤
      ((Q_L_priv lt).card + 2 * (H_L lt).card) * 2 ^ Fintype.card V := by sorry

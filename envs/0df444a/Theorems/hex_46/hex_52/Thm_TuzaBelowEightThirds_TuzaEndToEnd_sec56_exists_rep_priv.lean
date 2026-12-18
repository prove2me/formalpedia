-- Prove2me | Theorems.hex_46.hex_52.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_exists_rep_priv
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_exists_rep_priv
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:57:19.802806+00:00
-- url     : https://prove2.me/theorems/46529614-3461-5f6f-8d0c-efe63298e423
-- title:
--   Existence of a Hinge-Injective Representative Private-Source Subset
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, let $Q_L^{\mathrm{priv}}$ be the set of private singleton-group sources, and let $H_L$ be their set of distinct hinges. There exists a representative subset $R_{\mathrm{rep}} \subseteq Q_L^{\mathrm{priv}}$ such that
--
--   $$
--   |R_{\mathrm{rep}}| = |H_L| \quad \text{and} \quad \forall q_1, q_2 \in R_{\mathrm{rep}},\; \mathrm{hinge}(q_1) = \mathrm{hinge}(q_2) \implies q_1 = q_2.
--   $$
--
--   Selecting one private source per distinct hinge guarantees that the resulting $j = |H_L|$ tetrahedral marks in Sections 4-5 are pairwise edge-disjoint.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Sections 2 and 4 (TuzaSection56.lean)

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_exists_rep_priv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    ∃ R_rep : Finset (Finset V),
      R_rep ⊆ Q_L_priv lt ∧
      R_rep.card = (H_L lt).card ∧
      ∀ q₁ ∈ R_rep, ∀ q₂ ∈ R_rep, hingeEdgeSet lt q₁ = hingeEdgeSet lt q₂ → q₁ = q₂ := by sorry

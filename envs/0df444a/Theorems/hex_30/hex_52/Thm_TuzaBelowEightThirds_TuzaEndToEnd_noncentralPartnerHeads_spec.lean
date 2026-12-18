-- Prove2me | Theorems.hex_30.hex_52.Thm_TuzaBelowEightThirds_TuzaEndToEnd_noncentralPartnerHeads_spec
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.noncentralPartnerHeads_spec
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:55:39.604796+00:00
-- url     : https://prove2.me/theorems/30524ed3-0a5a-5a18-b388-6f28b97095b8
-- title:
--   Disjointness and Cardinality Cap for Noncentral Gate Partner Apices
-- statement:
--   Let $g$ be the $i$-th greedy page group of size $\delta = |g.\mathrm{sources}|$ in a lexicographically optimal three-packing $(O, A, P)$ of $G = (V, E)$, and let $q \in g.\mathrm{sources}$ have noncentral tail $b$, apex $z$, and noncentral partner head set $S = \mathrm{noncentralPartnerHeads}(i, q)$ (the apices of remaining sources $q' \ne q$ sharing $q$'s noncentral side and participating in a two-gate check triangle on $q$'s noncentral gate). Then
--
--   $$
--   b \ne z, \qquad b \notin S, \qquad z \notin S, \qquad |S| \le \delta - 1.
--   $$
--
--   This specification establishes the distinct-vertex independence hypotheses and degree bound needed to price the conditional noncentral gate rule for groups of size $\delta \in \{2, 3\}$.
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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.noncentralPartnerHeads_spec [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (idx : Fin (greedyGroups lt).length) {q : Finset V}
    (hq : q ∈ (greedyGroups lt)[idx.1].sources) :
    let g := (greedyGroups lt)[idx.1]
    have hqs : q ∈ singleSources lt :=
      (greedyGroups_spec lt).union_eq ▸ mem_groupUnion_iff.mpr ⟨g, List.getElem_mem idx.2, hq⟩
    have hc : g.center ∈ singleSides lt q :=
      (greedyGroups_spec lt).center_mem_each g (List.getElem_mem idx.2) q hq
    have hcards := central_noncentral_cards hqs hc
    let b := uniqElem hcards.2.1
    let z := uniqElem hcards.2.2.2.2.2
    let S := noncentralPartnerHeads lt idx q hq
    b ≠ z ∧ b ∉ S ∧ z ∉ S ∧ S.card ≤ g.sources.card - 1 := by sorry

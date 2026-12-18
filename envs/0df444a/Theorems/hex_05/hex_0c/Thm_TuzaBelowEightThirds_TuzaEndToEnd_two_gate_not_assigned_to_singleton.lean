-- Prove2me | Theorems.hex_05.hex_0c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_two_gate_not_assigned_to_singleton
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.two_gate_not_assigned_to_singleton
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T21:00:26.730894+00:00
-- url     : https://prove2.me/theorems/050ce417-6712-585b-9a9f-a545be2d0279
-- title:
--   Earlier greedy group of a two-gate check-triangle pair has size at least two
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $J$ be a two-gate check triangle with $\mathrm{checkSources}(\mathrm{lt}, J) = \{q_1, q_2\}$ ($q_1 \ne q_2$). Suppose $q_1$ and $q_2$ belong to greedy groups at indices $i_1$ and $i_2$, respectively, in $\mathrm{greedyGroups}(\mathrm{lt})$. Then the group formed at the earlier step $m = \min(i_1, i_2)$ is nonsingleton:
--
--   $$
--   2 \le \bigl|(\mathrm{greedyGroups}(\mathrm{lt}))[\min(i_1, i_2)].\mathrm{sources}\bigr|.
--   $$
--
--   In particular, no two-gate contact can ever occur between two sources both belonging to singleton groups $Q_L$, and every two-gate contact is charged to the earlier nonsingleton group.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.two_gate_not_assigned_to_singleton {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {J q₁ q₂ : Finset V} {i₁ i₂ : ℕ}
    (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q₁, q₂}) (hqne : q₁ ≠ q₂)
    (hi1 : i₁ < (greedyGroups lt).length) (hi2 : i₂ < (greedyGroups lt).length)
    (hq1_in : q₁ ∈ (greedyGroups lt)[i₁].sources)
    (hq2_in : q₂ ∈ (greedyGroups lt)[i₂].sources) :
    2 ≤ ((greedyGroups lt)[min i₁ i₂]'(min_lt_iff.mpr (Or.inl hi1))).sources.card := by sorry

-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sum_min_two_le_card
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:31.042513+00:00
-- url     : https://prove2.me/submissions/7b97ae33-d822-469b-9dc8-1f3614f2e679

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (S_rem : Finset (Finset V))
    (hS : ∀ T ∈ S_rem, posOfBoundary lt.O lt.A T ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)) :
    ∑ R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P),
      min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2 ≤ S_rem.card := by
  let UT := untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)
  calc
    ∑ R' ∈ UT, min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2
        ≤ ∑ R' ∈ UT, (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card :=
      Finset.sum_le_sum (fun _ _ => min_le_left _ _)
    _ = (UT.biUnion (fun R' => S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R'))).card := by
      refine (Finset.card_biUnion ?_).symm
      intro R₁ _ R₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ = S_rem.card := by
      congr 1
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hT, _⟩ => hT, fun hT => ⟨posOfBoundary lt.O lt.A T, hS T hT, hT, rfl⟩⟩

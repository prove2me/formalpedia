-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.greedyGroups_noncentral_partners_le
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:06.92931+00:00
-- url     : https://prove2.me/submissions/79644700-3d0c-43ce-99b3-59133b24b9f2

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

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {i : ℕ} (hi : i < (greedyGroups lt).length) {q : Finset V}
    (hq : q ∈ (greedyGroups lt)[i].sources) {e' : Sym2 V} (he' : e' ∈ singleSides lt q) :
    ((sideSources lt (groupUnion ((greedyGroups lt).drop i)) e').erase q).card ≤
      (greedyGroups lt)[i].sources.card - 1 := by
  have hq_rem : q ∈ groupUnion ((greedyGroups lt).drop i) := by
    apply mem_groupUnion_iff.mpr
    refine ⟨(greedyGroups lt)[i], ?_, hq⟩
    have hget : ((greedyGroups lt).drop i)[0]'(by simp; omega) = (greedyGroups lt)[i] := by
      simp
    rw [← hget]
    exact List.getElem_mem _
  have hq_side : q ∈ sideSources lt (groupUnion ((greedyGroups lt).drop i)) e' :=
    Finset.mem_filter.mpr ⟨hq_rem, he'⟩
  have hdeg := greedyGroups_step_degree lt hi e'
  unfold sideDeg at hdeg
  rw [Finset.card_erase_of_mem hq_side]
  omega

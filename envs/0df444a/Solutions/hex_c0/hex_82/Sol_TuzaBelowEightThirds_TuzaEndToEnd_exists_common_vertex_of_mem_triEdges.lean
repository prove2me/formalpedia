-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.exists_common_vertex_of_mem_triEdges
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:05.779135+00:00
-- url     : https://prove2.me/submissions/3f58e433-77af-47db-8bc5-bc66c6d20e1b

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {T : Finset V} {e₁ e₂ : Sym2 V}
    (hT : T.card = 3) (h1 : e₁ ∈ triEdges T) (h2 : e₂ ∈ triEdges T) :
    ∃ w : V, w ∈ e₁ ∧ w ∈ e₂ := by
  obtain ⟨u₁, hu₁, v₁, hv₁, huv₁, rfl⟩ := mem_triEdges_iff.mp h1
  obtain ⟨u₂, hu₂, v₂, hv₂, huv₂, rfl⟩ := mem_triEdges_iff.mp h2
  by_contra hnone
  push Not at hnone
  have hdisj : Disjoint ({u₁, v₁} : Finset V) ({u₂, v₂} : Finset V) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    exact hnone w (Sym2.mem_iff.mpr hw1) (Sym2.mem_iff.mpr hw2)
  have hsub : ({u₁, v₁} : Finset V) ∪ ({u₂, v₂} : Finset V) ⊆ T := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with (rfl | rfl) | (rfl | rfl) <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv₁, Finset.card_pair huv₂, hT] at hle
  omega

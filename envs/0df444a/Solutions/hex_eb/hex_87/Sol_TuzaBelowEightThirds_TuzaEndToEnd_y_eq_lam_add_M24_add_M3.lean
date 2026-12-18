-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.y_eq_lam_add_M24_add_M3
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:04:12.671556+00:00
-- url     : https://prove2.me/submissions/77260a3e-054b-4b9a-a8a3-d0553151c620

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

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section SourceDecomposition

variable {V : Type*} [DecidableEq V]


end SourceDecomposition


section ReplacementAndCollisions

variable {V : Type*} [DecidableEq V]


end ReplacementAndCollisions


section ContactClassification

variable {V : Type*} [DecidableEq V]


end ContactClassification


section GreedyGrouping

variable {V : Type*} [DecidableEq V]


 theorem list_filter_disjoint_length {α : Type*} (l : List α) (p q r : α → Bool)
    (hpq : ∀ x ∈ l, ¬ (p x = true ∧ q x = true))
    (hpr : ∀ x ∈ l, ¬ (p x = true ∧ r x = true))
    (hqr : ∀ x ∈ l, ¬ (q x = true ∧ r x = true))
    (hcov : ∀ x ∈ l, p x = true ∨ q x = true ∨ r x = true) :
    l.length = (l.filter p).length + (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ih' := ih
      (fun x hx => hpq x (List.mem_cons_of_mem a hx))
      (fun x hx => hpr x (List.mem_cons_of_mem a hx))
      (fun x hx => hqr x (List.mem_cons_of_mem a hx))
      (fun x hx => hcov x (List.mem_cons_of_mem a hx))
    have ha_pq := hpq a (List.mem_cons_self ..)
    have ha_pr := hpr a (List.mem_cons_self ..)
    have ha_qr := hqr a (List.mem_cons_self ..)
    have ha_cov := hcov a (List.mem_cons_self ..)
    simp only [List.length_cons, List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp_all <;> omega


end GreedyGrouping


section PageCovers

variable {V : Type*} [DecidableEq V]


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    (greedyGroups lt).length =
      (singletonGroups lt).length + (size24Groups lt).length + (size3Groups lt).length := by
  have hne := (greedyGroups_spec lt).nonempty_each
  apply list_filter_disjoint_length
  · intro g _ h; simp only [decide_eq_true_eq] at h; omega
  · intro g _ h; simp only [decide_eq_true_eq] at h; omega
  · intro g _ h; simp only [decide_eq_true_eq] at h; omega
  · intro g hg
    have hpos : 1 ≤ g.sources.card := Finset.card_pos.mpr (hne g hg)
    simp only [decide_eq_true_eq]
    omega

-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_noncross_edge
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:05:14.453626+00:00
-- url     : https://prove2.me/submissions/2b3c917c-03ee-4966-ad03-00bbeb6c071d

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
import Theorems.hex_34.hex_80.Thm_TuzaBelowEightThirds_TuzaEndToEnd_pow_mul_card_filter_local

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TrianglesAndPackings

variable {V : Type*} [DecidableEq V]


end TrianglesAndPackings

section Invariants

variable {V : Type*} [Fintype V] [DecidableEq V]


end Invariants

section ClusterDecomposition

variable {V : Type*} [DecidableEq V]


variable [Fintype V]


end ClusterDecomposition


section LexOptimal

variable {V : Type*} [DecidableEq V]


end LexOptimal


section IndependentDomains

variable {V : Type*} [DecidableEq V]


end IndependentDomains


section ColoringCalculus


/-- Exact weight 4 for a noncrossing edge `u ≠ v`:
`8 * |{c | c u = c v}| = 4 * 2^|V|`. -/
theorem noncross_weight {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    8 * (Finset.univ.filter (fun c : V → Bool => c u = c v)).card = 4 * 2 ^ Fintype.card V := by
  have h := pow_mul_card_filter_local (emb2 huv) (fun g : Fin 2 → Bool => g 0 = g 1)
  have hcount : (Finset.univ.filter (fun g : Fin 2 → Bool => g 0 = g 1)).card = 2 := by decide
  rw [hcount] at h
  change 2 ^ 2 * (Finset.univ.filter (fun c : V → Bool => c u = c v)).card =
    2 * 2 ^ Fintype.card V at h
  omega


end ColoringCalculus


section KonigBipartite

variable {α β : Type*}


end KonigBipartite

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    8 * ruleCount ⟨e, fun c => !isCross c e⟩ = 4 * 2 ^ Fintype.card V := by
  refine Sym2.ind (fun u v huv => ?_) e he
  have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using huv
  have hfilt : Finset.univ.filter (fun c : V → Bool => (!isCross c s(u, v)) = true) =
      Finset.univ.filter (fun c : V → Bool => c u = c v) := by
    ext c; simp [isCross_mk]
  unfold ruleCount
  rw [hfilt]
  exact noncross_weight hne

-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.singlePage_unique
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:04:18.558983+00:00
-- url     : https://prove2.me/submissions/92b409f6-f5b4-4674-ad10-afc9503e6c4c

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
import Theorems.hex_60.hex_87.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isFreePage_iff_exists_freeApex

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q F : Finset V} (hq : q ∈ singleSources lt)
    (hF : IsFreePage lt q F) : F = singlePage lt q := by
  have hcard1 : (freeApices lt q).card = 1 := (Finset.mem_filter.mp hq).2
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨y, hy, rfl⟩ := isFreePage_iff_exists_freeApex.mp hF
  rw [hx_eq, Finset.mem_singleton] at hy
  subst hy
  exact (singlePage_eq_freePageOf hx_eq).symm

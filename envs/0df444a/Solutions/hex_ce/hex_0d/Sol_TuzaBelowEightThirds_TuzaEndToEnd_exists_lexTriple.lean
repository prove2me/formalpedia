-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.exists_lexTriple
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:05.98536+00:00
-- url     : https://prove2.me/submissions/35a2e40b-6d9d-4999-a320-2f4d61f2a7f5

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


 theorem exists_lex_max_aux {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (f1 f2 f3 f4 : α → ℕ) :
    ∃ x ∈ S,
      (∀ y ∈ S, f1 y ≤ f1 x) ∧
      (∀ y ∈ S, f1 y = f1 x → f2 y ≤ f2 x) ∧
      (∀ y ∈ S, f1 y = f1 x → f2 y = f2 x → f3 y ≤ f3 x) ∧
      (∀ y ∈ S, f1 y = f1 x → f2 y = f2 x → f3 y = f3 x → f4 y ≤ f4 x) := by
  obtain ⟨x1, hx1, hmax1⟩ := Finset.exists_max_image S f1 hS
  let S1 := S.filter (fun y => f1 y = f1 x1)
  have hS1 : S1.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨hx1, rfl⟩⟩
  obtain ⟨x2, hx2, hmax2⟩ := Finset.exists_max_image S1 f2 hS1
  let S2 := S1.filter (fun y => f2 y = f2 x2)
  have hS2 : S2.Nonempty := ⟨x2, Finset.mem_filter.mpr ⟨hx2, rfl⟩⟩
  obtain ⟨x3, hx3, hmax3⟩ := Finset.exists_max_image S2 f3 hS2
  let S3 := S2.filter (fun y => f3 y = f3 x3)
  have hS3 : S3.Nonempty := ⟨x3, Finset.mem_filter.mpr ⟨hx3, rfl⟩⟩
  obtain ⟨x, hx, hmax4⟩ := Finset.exists_max_image S3 f4 hS3
  have hxS2 : x ∈ S2 := (Finset.mem_filter.mp hx).1
  have hxS1 : x ∈ S1 := (Finset.mem_filter.mp hxS2).1
  have hxS : x ∈ S := (Finset.mem_filter.mp hxS1).1
  have hf1 : f1 x = f1 x1 := (Finset.mem_filter.mp hxS1).2
  have hf2 : f2 x = f2 x2 := (Finset.mem_filter.mp hxS2).2
  have hf3 : f3 x = f3 x3 := (Finset.mem_filter.mp hx).2
  refine ⟨x, hxS, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hf1]
    exact hmax1 y hy
  · intro y hy h1
    rw [hf2]
    exact hmax2 y (Finset.mem_filter.mpr ⟨hy, h1.trans hf1⟩)
  · intro y hy h1 h2
    rw [hf3]
    exact hmax3 y (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy, h1.trans hf1⟩, h2.trans hf2⟩)
  · intro y hy h1 h2 h3
    exact hmax4 y (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy, h1.trans hf1⟩, h2.trans hf2⟩,
       h3.trans hf3⟩)


end LexOptimal


section IndependentDomains

variable {V : Type*} [DecidableEq V]


end IndependentDomains


section ColoringCalculus


end ColoringCalculus


section KonigBipartite

variable {α β : Type*}


end KonigBipartite

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nonempty (LexTriple G) := by
  classical
  let Pks := packingsFinset G
  let S0 : Finset (Finset (Finset V) × Finset (Finset V) × Finset (Finset V)) :=
    (Pks ×ˢ (Pks ×ˢ Pks)).filter (fun t => ValidTriple G t.1 t.2.1 t.2.2)
  have hmem_S0 : ∀ O' A' P', ValidTriple G O' A' P' → (O', A', P') ∈ S0 := by
    intro O' A' P' hv
    have hP'_G : IsTrianglePacking G P' := (isTrianglePacking_deleteEdges_iff.mp hv.P_pack).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_packingsFinset_iff.mpr hv.O_pack,
      Finset.mem_product.mpr ⟨mem_packingsFinset_iff.mpr hv.A_pack,
        mem_packingsFinset_iff.mpr hP'_G⟩⟩, hv⟩
  have hS0_ne : S0.Nonempty := ⟨(∅, ∅, ∅), hmem_S0 ∅ ∅ ∅ ⟨isTrianglePacking_empty G,
    isTrianglePacking_empty G, fun _ h => (Finset.notMem_empty _ h).elim,
    isTrianglePacking_empty _⟩⟩
  obtain ⟨⟨O, A, P⟩, hmem, hm1, hm2, hm3, hm4⟩ :=
    exists_lex_max_aux S0 hS0_ne
      (fun t => t.1.card) (fun t => t.2.1.card)
      (fun t => (Q t.1 t.2.2).card) (fun t => t.2.2.card)
  refine ⟨⟨O, A, P, (Finset.mem_filter.mp hmem).2, ?_, ?_, ?_, ?_⟩⟩
  · intro O' A' P' hv
    exact hm1 (O', A', P') (hmem_S0 O' A' P' hv)
  · intro O' A' P' hv h1
    exact hm2 (O', A', P') (hmem_S0 O' A' P' hv) h1
  · intro O' A' P' hv h1 h2
    exact hm3 (O', A', P') (hmem_S0 O' A' P' hv) h1 h2
  · intro O' A' P' hv h1 h2 h3
    exact hm4 (O', A', P') (hmem_S0 O' A' P' hv) h1 h2 h3

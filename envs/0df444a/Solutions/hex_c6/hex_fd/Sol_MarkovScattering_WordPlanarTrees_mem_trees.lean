-- Prove2me | solution 1 for MarkovScattering.WordPlanarTrees.mem_trees
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:15:45.018354+00:00
-- url     : https://prove2.me/submissions/8f18e94c-afa1-4f44-a003-19cb961499cf

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Logic.Relation
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle
import Definitions.hex_02.hex_fa.Def_MarkovScatteringPlanar_WordChain
import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry
import Definitions.hex_45.hex_af.Def_MarkovScatteringPlanar_WordPlanarTrees

open scoped BigOperators

namespace MarkovScattering.WordPlanarTrees

open WordGeometry

variable {m : ℕ}

section Sum

variable {K : Type*} [Field K]

end Sum

end MarkovScattering.WordPlanarTrees

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering.WordPlanarTrees
open WordGeometry
variable {m : ℕ}
theorem solution (T : Tree m) (S : Finset (Fin m)) : T ∈ trees S ↔ OrderedOn T S := by
  by_cases hS : S.Nonempty
  · rw [trees, if_pos hS]
    cases T with
    | tip =>
      constructor
      · intro h
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
        obtain ⟨⟨L, R⟩, _, heq⟩ := Finset.mem_map.mp ha
        cases heq
      · intro h
        exact (hS.ne_empty h).elim
    | node a L R =>
      constructor
      · intro h
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp h
        obtain ⟨⟨L', R'⟩, hmem, heq⟩ := Finset.mem_map.mp hb
        change Tree.node b.val L' R' = Tree.node a L R at heq
        obtain ⟨rfl, rfl, rfl⟩ := Tree.node.inj heq
        obtain ⟨hL, hR⟩ := Finset.mem_product.mp hmem
        have hb := b.property
        exact ⟨hb, (solution L' (left S b.val)).mp hL, (solution R' (right S b.val)).mp hR⟩
      · rintro ⟨ha, hL, hR⟩
        exact Finset.mem_biUnion.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _,
          Finset.mem_map.mpr ⟨(L, R), Finset.mem_product.mpr
            ⟨(solution L (left S a)).mpr hL, (solution R (right S a)).mpr hR⟩, rfl⟩⟩
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [trees, if_neg hS]
    subst S
    cases T <;> simp [OrderedOn]
termination_by S.card
decreasing_by
  all_goals first
    | exact Finset.card_lt_card (left_ssubset ‹_ ∈ S›)
    | exact Finset.card_lt_card (right_ssubset ‹_ ∈ S›)

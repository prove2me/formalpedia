-- Prove2me | solution 1 for QPurityAmp.Choi.feasible_rows_ordered
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:14:52.535577+00:00
-- url     : https://prove2.me/submissions/a7c2e82d-e7d8-4c75-b7cf-6e9f39dcf78d

import Mathlib
import Definitions.hex_2a.hex_9f.Def_QPurityAmp_Choi_OptimalChoi

set_option autoImplicit false

namespace QPAFRO
open QPurityAmp.Choi QAlgorithms.Schur

lemma rowLen_shifted {d n : ℕ} (vs : Partition d n) (i : {i : Fin d // IsFeasibleRow vs i})
    (r : ℕ) : (shiftedYD vs i).rowLen r = shiftedLen vs i.val r := by
  have key : ∀ c, (r, c) ∈ shiftedYD vs i ↔ c < shiftedLen vs i.val r := by
    intro c
    show (r, c) ∈ ((Finset.range d) ×ˢ (Finset.range (vs.val.rowLen 0 + 1))).filter
      (fun rc => rc.2 < shiftedLen vs i.val rc.1) ↔ _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      have hr : r < d := by
        by_contra hr; unfold shiftedLen at h; rw [if_neg hr] at h; omega
      refine ⟨⟨hr, ?_⟩, h⟩
      have h1 : shiftedLen vs i.val r ≤ vs.val.rowLen r + 1 := by
        unfold shiftedLen; rw [if_pos hr]; omega
      have h2 := vs.val.rowLen_anti 0 r (Nat.zero_le r)
      omega
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    have := (key _).1 (YoungDiagram.mem_iff_lt_rowLen.2 hlt)
    omega
  · by_contra hlt; push Not at hlt
    have := YoungDiagram.mem_iff_lt_rowLen.1 ((key _).2 hlt)
    omega

lemma sum_shifted {d n : ℕ} (vs : Partition d n) (i : Fin d) (k : ℕ) :
    ∑ a ∈ Finset.range k, shiftedLen vs i a + (if i.val < k then 1 else 0) =
      ∑ a ∈ Finset.range k, (if a < d then vs.val.rowLen a + 1 else 0) := by
  have : ∀ a ∈ Finset.range k, (if a < d then vs.val.rowLen a + 1 else 0) =
      shiftedLen vs i a + (if a = i.val then 1 else 0) := by
    intro a _
    unfold shiftedLen
    by_cases ha : a < d
    · rw [if_pos ha, if_pos ha]; split_ifs <;> omega
    · rw [if_neg ha, if_neg ha]
      have : a ≠ i.val := fun h => ha (h ▸ i.2)
      rw [if_neg this]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_range]

theorem main {d n : ℕ} (vs : Partition d n)
    (i j : {i : Fin d // IsFeasibleRow vs i}) (hij : i.val ≤ j.val) :
    DomLE (shiftedYD vs i) (shiftedYD vs j) := by
  intro k
  simp_rw [rowLen_shifted]
  have hi := sum_shifted vs i.val k
  have hj := sum_shifted vs j.val k
  have : (if j.val.val < k then 1 else 0) ≤ (if i.val.val < k then 1 else 0) := by
    have : i.val.val ≤ j.val.val := hij
    split_ifs <;> omega
  omega

end QPAFRO

open QPurityAmp.Choi QAlgorithms.Schur in
theorem solution {d n : ℕ} (vs : Partition d n)
    (i j : {i : Fin d // IsFeasibleRow vs i}) (hij : i.val ≤ j.val) :
    DomLE (shiftedYD vs i) (shiftedYD vs j) :=
  QPAFRO.main vs i j hij

#print axioms solution

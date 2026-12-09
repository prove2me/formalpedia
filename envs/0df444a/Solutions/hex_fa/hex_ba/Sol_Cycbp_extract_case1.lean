-- Prove2me | solution 1 for Cycbp.extract_case1
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:55:12.625412+00:00
-- url     : https://prove2.me/submissions/62111e2d-366d-4494-ab3f-e8c69a7f56de

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Theorems.hex_29.hex_d8.Thm_Cycbp_walk_between

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem mem_pset {n : ℕ} {f : ℕ → V} {z : V} : z ∈ pset n f ↔ ∃ i, i < n ∧ f i = z := by
  simp [pset]

theorem pset_card_le (n : ℕ) (f : ℕ → V) : (pset n f).card ≤ n := by
  unfold pset; exact (Finset.card_image_le).trans (by simp)

theorem pset_card {n : ℕ} {f : ℕ → V} {a b : V} (hf : IsPathFn G n f a b) : (pset n f).card = n := by
  unfold pset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact hf.inj i j hi hj e

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable (hk5 : 5 ≤ k) {x y : V} {d : ℕ} {p : ℕ → V} (hP : IsPathFn G (d + 1) p x y)
  (hd : d + 2 ≤ k) {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b)
include hk5 hP hd hQ

/-- **Case 1**: `P` and `Q` share at least two vertices. -/
theorem solution (h2 : 2 ≤ (pset (d + 1) p ∩ pset k q).card) :
    ∃ M W, Extracted G k x y M W := by
  have hPc := pset_card_le (d + 1) p
  have hQc := pset_card hQ
  have hu := Finset.card_union_add_card_inter (pset (d + 1) p) (pset k q)
  obtain ⟨u, hu'⟩ : (pset (d + 1) p ∩ pset k q).Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.mem_inter, mem_pset, mem_pset] at hu'
  obtain ⟨⟨j, hj, rfl⟩, ⟨tq, htq, etq⟩⟩ := hu'
  refine ⟨pset (d + 1) p ∪ pset k q, q, ⟨⟨a, b, hQ⟩, fun t ht => ?_, ?_, ?_, by omega, ?_⟩⟩
  · exact Finset.mem_union_right _ (mem_pset.mpr ⟨t, ht, rfl⟩)
  · exact Finset.mem_union_left _ (mem_pset.mpr ⟨0, by omega, hP.start⟩)
  · exact Finset.mem_union_left _ (mem_pset.mpr ⟨d, by omega, by rw [← hP.stop]; simp⟩)
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := mem_pset.mp hz
      obtain ⟨w, hw⟩ := walk_between hP (i := i) (j := j) hi hj
      refine ⟨tq, htq, w.copy rfl etq.symm, fun v hv => ?_⟩
      rw [Walk.support_copy] at hv
      obtain ⟨s, hs, rfl⟩ := hw v hv
      exact Finset.mem_union_left _ (mem_pset.mpr ⟨s, hs, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := mem_pset.mp hz
      exact ⟨i, hi, Walk.nil, fun v hv => by simp at hv; rw [hv]; exact Finset.mem_union_right _ hz⟩

-- Prove2me | solution 1 for Mata2024.Bridges.measurableDisjointCountableSelector
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:37:42.759028+00:00
-- url     : https://prove2.me/submissions/c76157f2-b30f-46d1-8f4c-624749797c25

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
set_option autoImplicit false
noncomputable section

theorem solution {U : Type} [MeasurableSpace U] (B : ℕ→Set U)
    (hm : ∀ n, MeasurableSet (B n)) (hD : Pairwise (fun i j => Disjoint (B i) (B j))) :
    ∃ f : U→ℕ, Measurable f ∧ ∀ u n, u ∈ B n → f u = n := by
  classical
  let f : U → ℕ := fun u => if h : ∃ n, u ∈ B n then Classical.choose h else 0
  have hf : ∀ u n, u ∈ B n → f u = n := by
    intro u n hu
    have h : ∃ n, u ∈ B n := ⟨n, hu⟩
    simp only [f, dif_pos h]
    by_contra hne
    exact (Set.disjoint_left.mp (hD hne) (Classical.choose_spec h)) hu
  refine ⟨f, measurable_to_countable' fun n => ?_, hf⟩
  have : f ⁻¹' {n} = B n ∪ (if n = 0 then (⋃ k, B k)ᶜ else ∅) := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, mem_union]
    constructor
    · intro h
      by_cases hu : ∃ k, u ∈ B k
      · obtain ⟨k, hk⟩ := hu
        rw [hf u k hk] at h; subst h; exact Or.inl hk
      · right
        have : f u = 0 := by simp only [f, dif_neg hu]
        have hn : n = 0 := by omega
        simp [hn]; simpa using hu
    · rintro (h | h)
      · exact hf u n h
      · split_ifs at h with hn
        · subst hn
          have hu : ¬ ∃ k, u ∈ B k := by simpa using h
          simp only [f, dif_neg hu]
        · simp at h
  rw [this]
  refine (hm n).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion hm).compl
  · exact MeasurableSet.empty

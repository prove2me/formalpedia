-- Prove2me | solution 1 for BoundedRandDistortion.fact_2_7_star
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:03:42.437054+00:00
-- url     : https://prove2.me/submissions/e7c63e22-e96a-4dd0-831d-0d62facb3b86

import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector

open BoundedRandDistortion

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (t : ℝ) (ht : 0 ≤ t) :
    voterFrac V (fun v => 2 * dStar E B v ≤ t) =
      voterFrac V (fun v => ∀ i j, E.prefers v i j → B.x i - B.x j ≤ t) := by
  classical
  congr 1
  funext v
  apply propext
  unfold dStar
  rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  erw [Finset.sup'_le_iff]
  constructor
  · intro h i j hij
    exact h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hij⟩)
  · rintro h ⟨i, j⟩ hmem
    change B.x i - B.x j ≤ t
    rcases (Finset.mem_filter.mp hmem).2 with he | he
    · change i = j at he
      simpa only [he, sub_self] using ht
    · exact h i j he

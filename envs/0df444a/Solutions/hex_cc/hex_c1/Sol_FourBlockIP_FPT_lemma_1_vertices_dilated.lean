-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_1_vertices_dilated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:58:22.896943+00:00
-- url     : https://prove2.me/submissions/42d87ddb-6038-4166-89d3-5725864ebd32

import Mathlib

open scoped Pointwise

theorem solution {ι : Type} [Fintype ι] {m : ℕ} (z : ι → Fin m → ℝ) (k : ℝ)
    (x : Fin m → ℝ) (hx : x ∈ Set.extremePoints ℝ (k • convexHull ℝ (Set.range z))) :
    ∃ i, x = k • z i := by
  rw [← convexHull_smul] at hx
  have h := extremePoints_convexHull_subset hx
  obtain ⟨y, ⟨i, rfl⟩, rfl⟩ := h
  exact ⟨i, rfl⟩

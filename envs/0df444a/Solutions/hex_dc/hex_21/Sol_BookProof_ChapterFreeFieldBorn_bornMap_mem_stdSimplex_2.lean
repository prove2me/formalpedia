-- Prove2me | solution 2 for BookProof.ChapterFreeFieldBorn.bornMap_mem_stdSimplex
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-06T07:36:20.621982+00:00
-- url     : https://prove2.me/submissions/4941f369-8e27-4093-9c02-e02f4a8f6060

import Definitions.hex_01.hex_12.Def_ChapterFreeFieldGaussian
import Definitions.hex_47.hex_a0.Def_ChapterFreeFieldSphere
import Definitions.hex_b4.hex_4e.Def_ChapterFreeFieldSphereSupport
import Mathlib
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn

open MeasureTheory BookProof.ChapterFreeFieldGaussian BookProof.ChapterFreeFieldSphere BookProof.ChapterFreeFieldSphereSupport BookProof.ChapterFreeFieldBorn in
theorem solution {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    bornMap x ∈ stdSimplex ℝ (Fin n) := by
  have h1 : ‖x‖ = 1 := by simpa using hx
  have h2 : ‖x‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := EuclideanSpace.norm_sq_eq x
  rw [h1] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  refine ⟨fun k => sq_nonneg (x k), ?_⟩
  simp only [bornMap]
  linarith

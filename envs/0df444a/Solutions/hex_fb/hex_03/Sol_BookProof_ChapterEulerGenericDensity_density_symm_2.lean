-- Prove2me | solution 2 for BookProof.ChapterEulerGenericDensity.density_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:19:15.838877+00:00
-- url     : https://prove2.me/submissions/f69aa358-e26d-4d63-a720-faa54daa328a

-- Generated from ChapterEulerGenericDensity.lean — theorem BookProof.ChapterEulerGenericDensity.density_symm
import Mathlib
import Definitions.hex_9a.hex_df.Def_ChapterEulerGenericDensity
open BookProof.ChapterEulerGenericDensity


open scoped Matrix
open Matrix


variable {d : ℕ}
theorem solution (θ : ℝ) (l w : Fin d → ℝ) :
    (Matrix.vecMulVec (eulerVec θ l w) (eulerVec θ l w))ᵀ
      = Matrix.vecMulVec (eulerVec θ l w) (eulerVec θ l w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

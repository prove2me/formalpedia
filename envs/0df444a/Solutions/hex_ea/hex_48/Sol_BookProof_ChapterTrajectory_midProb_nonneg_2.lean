-- Prove2me | solution 2 for BookProof.ChapterTrajectory.midProb_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:03:14.841331+00:00
-- url     : https://prove2.me/submissions/160a9442-64a0-4e7d-8dfd-52050710122b

-- Generated from ChapterTrajectory.lean — theorem BookProof.ChapterTrajectory.midProb_nonneg
import Mathlib
import Definitions.hex_9c.hex_fb.Def_ChapterTrajectory
open BookProof.ChapterTrajectory


open scoped BigOperators Matrix


variable {n : ℕ}
theorem solution (U : Matrix (Fin n) (Fin n) ℂ) (psi : Fin n → ℂ)
    (a : Fin n) : 0 ≤ midProb U psi a := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)

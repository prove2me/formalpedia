-- Prove2me | solution 2 for HlawkaGaussian.dbg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:35.303434+00:00
-- url     : https://prove2.me/submissions/1903f153-33f4-4957-99ec-97b833cfb1ae

import Mathlib
open MeasureTheory ProbabilityTheory
theorem solution : ∫ (t : ℝ), t ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

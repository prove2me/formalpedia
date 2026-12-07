-- Prove2me | solution 2 for PhysMeasureBasis.null_singleton_volume
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:11:01.127682+00:00
-- url     : https://prove2.me/submissions/39c8c759-f390-4a10-9ab6-5e96f0acc42c

-- Generated from PhysMeasureBasis.lean — theorem PhysMeasureBasis.null_singleton_volume
import Mathlib
import Definitions.hex_7d.hex_56.Def_PhysMeasureBasis
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open PhysMeasureBasis


open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

noncomputable section
theorem solution (y : ℝ) : volume ({y} : Set ℝ) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

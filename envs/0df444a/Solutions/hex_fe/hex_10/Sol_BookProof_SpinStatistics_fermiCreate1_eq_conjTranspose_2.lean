-- Prove2me | solution 2 for BookProof.SpinStatistics.fermiCreate1_eq_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:26.744485+00:00
-- url     : https://prove2.me/submissions/e14b6084-bbe8-465f-becc-59161acdd03e

-- Generated from ChapterSpinStatistics.lean — theorem BookProof.SpinStatistics.fermiCreate1_eq_conjTranspose
import Mathlib
import Definitions.hex_d1.hex_e0.Def_ChapterSpinStatistics
open BookProof.SpinStatistics



open Matrix
theorem solution : fermiCreate1 = fermiAnnih1ᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

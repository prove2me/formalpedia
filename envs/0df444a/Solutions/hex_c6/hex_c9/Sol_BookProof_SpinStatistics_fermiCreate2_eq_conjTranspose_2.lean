-- Prove2me | solution 2 for BookProof.SpinStatistics.fermiCreate2_eq_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:26.67441+00:00
-- url     : https://prove2.me/submissions/1a012bf6-e7c0-4685-b8f7-bf9d7cef7b43

-- Generated from ChapterSpinStatistics.lean — theorem BookProof.SpinStatistics.fermiCreate2_eq_conjTranspose
import Mathlib
import Definitions.hex_d1.hex_e0.Def_ChapterSpinStatistics
open BookProof.SpinStatistics



open Matrix
theorem solution : fermiCreate2 = fermiAnnih2ᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

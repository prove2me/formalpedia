-- Prove2me | solution 2 for BookProof.ChapterE2.stick_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:31.197563+00:00
-- url     : https://prove2.me/submissions/fbe99325-cb92-4094-b2ad-63a7022efac7

-- Generated from ChapterE2.lean — theorem BookProof.ChapterE2.stick_eq
import Mathlib
import Definitions.hex_01.hex_c6.Def_ChapterE2
open BookProof.ChapterE2


open scoped BigOperators
open Finset
theorem solution (θ : ℕ → ℝ) (n : ℕ) :
    stick θ n = remainder θ n * Real.cos (θ n) ^ 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

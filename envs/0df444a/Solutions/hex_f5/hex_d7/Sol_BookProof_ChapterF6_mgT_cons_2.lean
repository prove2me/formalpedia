-- Prove2me | solution 2 for BookProof.ChapterF6.mgT_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:59.447205+00:00
-- url     : https://prove2.me/submissions/ad4d5f07-ce87-4cb0-8746-253fed860663

-- Generated from ChapterF6.lean — theorem BookProof.ChapterF6.mgT_cons
import Mathlib
import Definitions.hex_5e.hex_c1.Def_ChapterF6
open BookProof.ChapterF6


open scoped BigOperators


variable {α : Type*} [DecidableEq α]
theorem solution (k : ℕ) (T : α →₀ ℕ) (x : α) (xs : List α) :
    mgT k T (x :: xs) = mgT k (mgStep k T x) xs := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

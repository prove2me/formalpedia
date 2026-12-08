-- Prove2me | solution 3 for BookProof.ChapterF6.mgT_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:10.428501+00:00
-- url     : https://prove2.me/submissions/64daaa21-501b-4745-ad80-4ac43034c4b5

-- Generated from ChapterF6.lean — theorem BookProof.ChapterF6.mgT_cons
import Mathlib
import Definitions.hex_5e.hex_c1.Def_ChapterF6
open BookProof.ChapterF6


open scoped BigOperators


variable {α : Type*} [DecidableEq α]
theorem solution (k : ℕ) (T : α →₀ ℕ) (x : α) (xs : List α) :
    mgT k T (x :: xs) = mgT k (mgStep k T x) xs := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold mgT; try unfold mgStep; first | rfl | omega | ring | norm_num | simp_all | grind)

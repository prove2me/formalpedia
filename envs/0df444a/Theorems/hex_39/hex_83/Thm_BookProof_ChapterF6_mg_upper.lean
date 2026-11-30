-- Prove2me | Theorems.hex_39.hex_83.Thm_BookProof_ChapterF6_mg_upper
-- name    : BookProof.ChapterF6.mg_upper
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T05:03:12.657682+00:00
-- url     : https://prove2.me/theorems/3983dc31-0748-4f06-9670-2ba24519c9ad
-- title:
--   `BookProof.ChapterF6.mg_upper` (k : ℕ) (s : List α) (y : α) : (mg k s) y ≤ s.count y
-- statement:
--   Prove the following Lean 4 theorem from `ChapterF6`.
--
--   `BookProof.ChapterF6.mg_upper` (k : ℕ) (s : List α) (y : α) : (mg k s) y ≤ s.count y
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterF6.mg_upper`.

-- Generated from ChapterF6.lean — theorem BookProof.ChapterF6.mg_upper
import Mathlib
import Definitions.hex_5e.hex_c1.Def_ChapterF6
open BookProof.ChapterF6


open scoped BigOperators


variable {α : Type*} [DecidableEq α]

theorem BookProof.ChapterF6.mg_upper (k : ℕ) (s : List α) (y : α) : (mg k s) y ≤ s.count y := by sorry

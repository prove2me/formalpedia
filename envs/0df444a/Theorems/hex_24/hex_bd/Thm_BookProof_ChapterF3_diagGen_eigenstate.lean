-- Prove2me | Theorems.hex_24.hex_bd.Thm_BookProof_ChapterF3_diagGen_eigenstate
-- name    : BookProof.ChapterF3.diagGen_eigenstate
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T03:49:16.907769+00:00
-- url     : https://prove2.me/theorems/24bd50fb-df7b-4a52-96e3-67c7ef9dacb1
-- title:
--   `BookProof.ChapterF3.diagGen_eigenstate` (a : ℂ) (n : ℕ) : (a • ChapterF1.numberOp) (X ^ n) = (a * n) • X ^ n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterF3`.
--
--   `BookProof.ChapterF3.diagGen_eigenstate` (a : ℂ) (n : ℕ) : (a • ChapterF1.numberOp) (X ^ n) = (a * n) • X ^ n
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterF3.diagGen_eigenstate`.

-- Generated from ChapterF3.lean — theorem BookProof.ChapterF3.diagGen_eigenstate
import Mathlib
import Definitions.hex_d1.hex_b0.Def_ChapterF3
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
open BookProof.GhostField
open BookProof.ChapterF3


open scoped BigOperators
open Polynomial


noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem BookProof.ChapterF3.diagGen_eigenstate (a : ℂ) (n : ℕ) :
    (a • ChapterF1.numberOp) (X ^ n) = (a * n) • X ^ n := by sorry

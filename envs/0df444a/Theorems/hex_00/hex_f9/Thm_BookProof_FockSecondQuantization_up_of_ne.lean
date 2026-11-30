-- Prove2me | Theorems.hex_00.hex_f9.Thm_BookProof_FockSecondQuantization_up_of_ne
-- name    : BookProof.FockSecondQuantization.up_of_ne
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-10T11:26:13.021193+00:00
-- url     : https://prove2.me/theorems/00f938d0-677d-4f99-82db-20d65b54bbc6
-- title:
--   {i j : ℕ} (α : Conf) (h : i ≠ j) : up j α i = α i
-- statement:
--   Lean 4 theorem `BookProof.FockSecondQuantization.up_of_ne` (module `BookProof.FockSecondQuantization`), source chapter `BookProof/ChapterFockSecondQuantization.lean`.
-- source:
--   https://github.com/leonardopedrio/timepiece/blob/61595bc/BookProof/ChapterFockSecondQuantization.lean

-- Generated from ChapterFockSecondQuantization.lean — theorem BookProof.FockSecondQuantization.up_of_ne
import Mathlib
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization







open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.FriedrichsExtension
open BookProof.HashimotoShiftInvert

noncomputable section

theorem BookProof.FockSecondQuantization.up_of_ne {i j : ℕ} (α : Conf) (h : i ≠ j) : up j α i = α i := by sorry

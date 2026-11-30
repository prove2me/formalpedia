-- Prove2me | Theorems.hex_25.hex_4d.Thm_BookProof_SmDiracYukawa_diagOp_symmetric
-- name    : BookProof.SmDiracYukawa.diagOp_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T23:00:51.96059+00:00
-- url     : https://prove2.me/theorems/254d29b8-6dd0-4f74-8b7c-c44542664631
-- title:
--   `BookProof.SmDiracYukawa.diagOp_symmetric` (d : Finset (Fin n) → ℝ) (ψ φ : FermiFock n) : (inner ℂ (diagOp d ψ) φ : ℂ) = inner ℂ ψ (diagOp d φ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmDiracYukawa`.
--
--   `BookProof.SmDiracYukawa.diagOp_symmetric` (d : Finset (Fin n) → ℝ) (ψ φ : FermiFock n) : (inner ℂ (diagOp d ψ) φ : ℂ) = inner ℂ ψ (diagOp d φ)
--
--   Formalization note: Lean 4 identifier `BookProof.SmDiracYukawa.diagOp_symmetric`.

-- Generated from ChapterSmDiracYukawa.lean — theorem BookProof.SmDiracYukawa.diagOp_symmetric
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
import Definitions.hex_e3.hex_c8.Def_ChapterAbelianDiagonalCountable
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.ChapterAbelianDiagonalCountable
open BookProof.SmCar
open BookProof.SmDiracYukawa



open Finset Matrix
open BookProof.SmCar BookProof.FarisLavine

variable {n : ℕ}

noncomputable section

theorem BookProof.SmDiracYukawa.diagOp_symmetric (d : Finset (Fin n) → ℝ) (ψ φ : FermiFock n) :
    (inner ℂ (diagOp d ψ) φ : ℂ) = inner ℂ ψ (diagOp d φ) := by sorry

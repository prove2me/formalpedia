-- Prove2me | Theorems.hex_22.hex_0d.Thm_BookProof_SmDiracYukawa_diagOp_normSq
-- name    : BookProof.SmDiracYukawa.diagOp_normSq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T23:15:13.731402+00:00
-- url     : https://prove2.me/theorems/220daee6-bda5-4268-9cf1-6e24b270334c
-- title:
--   `BookProof.SmDiracYukawa.diagOp_normSq` (d : Finset (Fin n) → ℝ) (ψ : FermiFock n) : ‖diagOp d ψ‖ ^ 2 = ∑ S : Finset (Fin n), (d S) ^ 2 * ‖ψ S‖ ^ 2
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmDiracYukawa`.
--
--   `BookProof.SmDiracYukawa.diagOp_normSq` (d : Finset (Fin n) → ℝ) (ψ : FermiFock n) : ‖diagOp d ψ‖ ^ 2 = ∑ S : Finset (Fin n), (d S) ^ 2 * ‖ψ S‖ ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.SmDiracYukawa.diagOp_normSq`.

-- Generated from ChapterSmDiracYukawa.lean — theorem BookProof.SmDiracYukawa.diagOp_normSq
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

theorem BookProof.SmDiracYukawa.diagOp_normSq (d : Finset (Fin n) → ℝ) (ψ : FermiFock n) :
    ‖diagOp d ψ‖ ^ 2 = ∑ S : Finset (Fin n), (d S) ^ 2 * ‖ψ S‖ ^ 2 := by sorry

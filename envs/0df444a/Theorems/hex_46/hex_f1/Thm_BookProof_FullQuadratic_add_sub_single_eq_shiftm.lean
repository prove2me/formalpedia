-- Prove2me | Theorems.hex_46.hex_f1.Thm_BookProof_FullQuadratic_add_sub_single_eq_shiftm
-- name    : BookProof.FullQuadratic.add_sub_single_eq_shiftm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T12:26:11.923119+00:00
-- url     : https://prove2.me/theorems/46f177de-39df-4206-bf5e-f6f8c7518074
-- title:
--   `BookProof.FullQuadratic.add_sub_single_eq_shiftm` {a : Fin d →₀ ℕ} {i j : Fin d} (hij : i ≠ j) : a + Finsupp.single j 1 - Finsupp.single i 1 = shiftm a j i
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFullQuadraticEsa`.
--
--   `BookProof.FullQuadratic.add_sub_single_eq_shiftm` {a : Fin d →₀ ℕ} {i j : Fin d} (hij : i ≠ j) : a + Finsupp.single j 1 - Finsupp.single i 1 = shiftm a j i
--
--   Formalization note: Lean 4 identifier `BookProof.FullQuadratic.add_sub_single_eq_shiftm`.

-- Generated from ChapterFullQuadraticEsa.lean — theorem BookProof.FullQuadratic.add_sub_single_eq_shiftm
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.FullQuadratic



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.CarlemanTwoStep
open BookProof.CarlemanSimplex
open BookProof.ModeQuadratic
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.FullQuadratic.add_sub_single_eq_shiftm {a : Fin d →₀ ℕ} {i j : Fin d} (hij : i ≠ j) :
    a + Finsupp.single j 1 - Finsupp.single i 1 = shiftm a j i := by sorry

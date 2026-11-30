-- Prove2me | Theorems.hex_46.hex_89.Thm_BookProof_FullQuadratic_hermiteMvNorm_add_pvec
-- name    : BookProof.FullQuadratic.hermiteMvNorm_add_pvec
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T12:30:25.166522+00:00
-- url     : https://prove2.me/theorems/468970be-d313-4946-8f8e-34d9109ad77c
-- title:
--   `BookProof.FullQuadratic.hermiteMvNorm_add_pvec` (i j : Fin d) (a : Fin d →₀ ℕ) : hermiteMvNorm (a + pvec i j) = hermiteMvNorm a * rcp a i j
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFullQuadraticEsa`.
--
--   `BookProof.FullQuadratic.hermiteMvNorm_add_pvec` (i j : Fin d) (a : Fin d →₀ ℕ) : hermiteMvNorm (a + pvec i j) = hermiteMvNorm a * rcp a i j
--
--   Formalization note: Lean 4 identifier `BookProof.FullQuadratic.hermiteMvNorm_add_pvec`.

-- Generated from ChapterFullQuadraticEsa.lean — theorem BookProof.FullQuadratic.hermiteMvNorm_add_pvec
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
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
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductBasis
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

theorem BookProof.FullQuadratic.hermiteMvNorm_add_pvec (i j : Fin d) (a : Fin d →₀ ℕ) :
    hermiteMvNorm (a + pvec i j) = hermiteMvNorm a * rcp a i j := by sorry

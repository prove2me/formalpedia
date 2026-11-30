-- Prove2me | Theorems.hex_43.hex_3e.Thm_BookProof_FullQuadratic_fqOp_symmetric
-- name    : BookProof.FullQuadratic.fqOp_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-24T09:09:27.18298+00:00
-- url     : https://prove2.me/theorems/433e489b-1a8b-43a2-b9c8-f1bd7296980a
-- title:
--   `BookProof.FullQuadratic.fqOp_symmetric` (P Q S : Fin d → Fin d → ℝ) (b b' : Fin d → ℝ) : SymmetricOn (polyGaussCore (d := d)) (fqOp P Q S b b')
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFullQuadraticEsa`.
--
--   `BookProof.FullQuadratic.fqOp_symmetric` (P Q S : Fin d → Fin d → ℝ) (b b' : Fin d → ℝ) : SymmetricOn (polyGaussCore (d := d)) (fqOp P Q S b b')
--
--   Formalization note: Lean 4 identifier `BookProof.FullQuadratic.fqOp_symmetric`.

-- Generated from ChapterFullQuadraticEsa.lean — theorem BookProof.FullQuadratic.fqOp_symmetric
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_70.hex_46.Def_ChapterCarlemanTwoStep
import Definitions.hex_04.hex_73.Def_ChapterCarlemanSimplex
import Definitions.hex_cf.hex_2b.Def_ChapterModeQuadraticEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.HermiteProductCore
open BookProof.FullQuadratic



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.FullQuadratic.fqOp_symmetric (P Q S : Fin d → Fin d → ℝ) (b b' : Fin d → ℝ) :
    SymmetricOn (polyGaussCore (d := d)) (fqOp P Q S b b') := by sorry

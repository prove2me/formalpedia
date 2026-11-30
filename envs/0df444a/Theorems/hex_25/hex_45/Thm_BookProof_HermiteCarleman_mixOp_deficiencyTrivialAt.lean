-- Prove2me | Theorems.hex_25.hex_45.Thm_BookProof_HermiteCarleman_mixOp_deficiencyTrivialAt
-- name    : BookProof.HermiteCarleman.mixOp_deficiencyTrivialAt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:25:46.400172+00:00
-- url     : https://prove2.me/theorems/25455273-78b3-4d3c-9258-91c0b2b6e21f
-- title:
--   `BookProof.HermiteCarleman.mixOp_deficiencyTrivialAt` (c b b' : Fin d → ℝ) {z : ℂ} (hz : z.im ≠ 0) : DeficiencyTrivialAt (polyGaussCore (d := d)) (mixOp c b b') z
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteCarlemanEsa`.
--
--   `BookProof.HermiteCarleman.mixOp_deficiencyTrivialAt` (c b b' : Fin d → ℝ) {z : ℂ} (hz : z.im ≠ 0) : DeficiencyTrivialAt (polyGaussCore (d := d)) (mixOp c b b') z
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteCarleman.mixOp_deficiencyTrivialAt`.

-- Generated from ChapterHermiteCarlemanEsa.lean — theorem BookProof.HermiteCarleman.mixOp_deficiencyTrivialAt
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_d6.hex_43.Def_ChapterHermiteCarlemanEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore
open BookProof.HyperbolicQuadratic
open BookProof.HermiteCarleman



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

variable {u : (Fin d →₀ ℕ) → ℂ} {lam : (Fin d →₀ ℕ) → ℝ} {amp : Fin d → ℂ} {z : ℂ}

theorem BookProof.HermiteCarleman.mixOp_deficiencyTrivialAt (c b b' : Fin d → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    DeficiencyTrivialAt (polyGaussCore (d := d)) (mixOp c b b') z := by sorry

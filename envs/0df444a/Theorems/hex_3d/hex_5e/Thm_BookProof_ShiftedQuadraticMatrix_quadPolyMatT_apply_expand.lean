-- Prove2me | Theorems.hex_3d.hex_5e.Thm_BookProof_ShiftedQuadraticMatrix_quadPolyMatT_apply_expand
-- name    : BookProof.ShiftedQuadraticMatrix.quadPolyMatT_apply_expand
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:45:17.211842+00:00
-- url     : https://prove2.me/theorems/3d5e4edb-7e58-4b64-befa-ea912c3603a5
-- title:
--   `BookProof.ShiftedQuadraticMatrix.quadPolyMatT_apply_expand` (a k : Vd d) (A : Matrix (Fin d) (Fin d) ℝ) (f : MvPolynomial (Fin d) ℂ) : quadPolyMatT a k A f = quadPolyMat A f + ∑ p
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticMatrixEsa`.
--
--   `BookProof.ShiftedQuadraticMatrix.quadPolyMatT_apply_expand` (a k : Vd d) (A : Matrix (Fin d) (Fin d) ℝ) (f : MvPolynomial (Fin d) ℂ) : quadPolyMatT a k A f = quadPolyMat A f + ∑ p, ∑ q, ((A p q * k q : ℝ) : ℂ) • momPoly p f + ∑ p, ∑ q, ((A p q * k p : ℝ) : ℂ) • momPoly q f + ∑ p, ∑ q, ((A p q * a q / 4 : ℝ) : ℂ) • (X p * f) + ∑ p, ∑ q, ((A p q * a p / 4 : ℝ) : ℂ) • (X q * f) + ∑ p, ∑ q, ((A p q * (k p * k q + a p * a q / 4) : ℝ) : ℂ) • f
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticMatrix.quadPolyMatT_apply_expand`.

-- Generated from ChapterShiftedQuadraticMatrixEsa.lean — theorem BookProof.ShiftedQuadraticMatrix.quadPolyMatT_apply_expand
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.HermiteProductCore
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadraticMatrix



open MeasureTheory MvPolynomial Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic
open BookProof.QuadraticRotation
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ShiftedQuadraticMatrix.quadPolyMatT_apply_expand (a k : Vd d) (A : Matrix (Fin d) (Fin d) ℝ)
    (f : MvPolynomial (Fin d) ℂ) :
    quadPolyMatT a k A f
      = quadPolyMat A f
        + ∑ p, ∑ q, ((A p q * k q : ℝ) : ℂ) • momPoly p f
        + ∑ p, ∑ q, ((A p q * k p : ℝ) : ℂ) • momPoly q f
        + ∑ p, ∑ q, ((A p q * a q / 4 : ℝ) : ℂ) • (X p * f)
        + ∑ p, ∑ q, ((A p q * a p / 4 : ℝ) : ℂ) • (X q * f)
        + ∑ p, ∑ q, ((A p q * (k p * k q + a p * a q / 4) : ℝ) : ℂ) • f := by sorry

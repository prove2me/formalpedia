-- Prove2me | Theorems.hex_05.hex_c4.Thm_BookProof_ShiftedQuadraticMatrix_shiftedHMatPoly_eq_quadPolyMat
-- name    : BookProof.ShiftedQuadraticMatrix.shiftedHMatPoly_eq_quadPolyMat
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:45:34.946982+00:00
-- url     : https://prove2.me/theorems/05c4025c-2e9d-4bbf-978f-9c67b9bda402
-- title:
--   `BookProof.ShiftedQuadraticMatrix.shiftedHMatPoly_eq_quadPolyMat` (a k : Vd d) {A : Matrix (Fin d) (Fin d) ℝ} (hsym : ∀ i j, A i j = A j i) (b b' : Fin d → ℝ) (ha : ∀ i, ∑ j, A i j
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticMatrixEsa`.
--
--   `BookProof.ShiftedQuadraticMatrix.shiftedHMatPoly_eq_quadPolyMat` (a k : Vd d) {A : Matrix (Fin d) (Fin d) ℝ} (hsym : ∀ i j, A i j = A j i) (b b' : Fin d → ℝ) (ha : ∀ i, ∑ j, A i j * a j = -2 * b i) (hk : ∀ i, ∑ j, A i j * k j = -(b' i) / 2) (f : MvPolynomial (Fin d) ℂ) : shiftedHMatPoly a k A b b' f = quadPolyMat A f + ((matShiftConst a k b b' : ℝ) : ℂ) • f
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticMatrix.shiftedHMatPoly_eq_quadPolyMat`.

-- Generated from ChapterShiftedQuadraticMatrixEsa.lean — theorem BookProof.ShiftedQuadraticMatrix.shiftedHMatPoly_eq_quadPolyMat
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
open BookProof.HermiteProductCore
open BookProof.NavierStokesFlow.DifferentialL2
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

theorem BookProof.ShiftedQuadraticMatrix.shiftedHMatPoly_eq_quadPolyMat (a k : Vd d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hsym : ∀ i j, A i j = A j i) (b b' : Fin d → ℝ)
    (ha : ∀ i, ∑ j, A i j * a j = -2 * b i)
    (hk : ∀ i, ∑ j, A i j * k j = -(b' i) / 2)
    (f : MvPolynomial (Fin d) ℂ) :
    shiftedHMatPoly a k A b b' f
      = quadPolyMat A f + ((matShiftConst a k b b' : ℝ) : ℂ) • f := by sorry

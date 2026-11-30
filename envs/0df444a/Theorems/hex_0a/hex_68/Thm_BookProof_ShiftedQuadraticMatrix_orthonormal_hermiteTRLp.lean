-- Prove2me | Theorems.hex_0a.hex_68.Thm_BookProof_ShiftedQuadraticMatrix_orthonormal_hermiteTRLp
-- name    : BookProof.ShiftedQuadraticMatrix.orthonormal_hermiteTRLp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:52:02.749889+00:00
-- url     : https://prove2.me/theorems/0a680ed9-17be-4acf-89a2-c283e2c3aafe
-- title:
--   `BookProof.ShiftedQuadraticMatrix.orthonormal_hermiteTRLp` {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1) (a k : Vd d) : Orthonormal ℂ (hermiteTRLp (d := d) O a k)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticMatrixEsa`.
--
--   `BookProof.ShiftedQuadraticMatrix.orthonormal_hermiteTRLp` {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1) (a k : Vd d) : Orthonormal ℂ (hermiteTRLp (d := d) O a k)
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticMatrix.orthonormal_hermiteTRLp`.

-- Generated from ChapterShiftedQuadraticMatrixEsa.lean — theorem BookProof.ShiftedQuadraticMatrix.orthonormal_hermiteTRLp
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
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
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore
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

theorem BookProof.ShiftedQuadraticMatrix.orthonormal_hermiteTRLp {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1)
    (a k : Vd d) : Orthonormal ℂ (hermiteTRLp (d := d) O a k) := by sorry

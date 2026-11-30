-- Prove2me | Theorems.hex_25.hex_37.Thm_BookProof_ShiftedQuadraticDegenerate_shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium
-- name    : BookProof.ShiftedQuadraticDegenerate.shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T22:59:41.096945+00:00
-- url     : https://prove2.me/theorems/25379d69-20e5-456e-9d29-41efc5cc6332
-- title:
--   `BookProof.ShiftedQuadraticDegenerate.shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium` {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (b b' : Fin d → ℝ) (a k : Vd d) (ha :
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticDegenerate`.
--
--   `BookProof.ShiftedQuadraticDegenerate.shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium` {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (b b' : Fin d → ℝ) (a k : Vd d) (ha : ∀ i, ∑ j, A i j * a j = -2 * b i) (hk : ∀ i, ∑ j, A i j * k j = -(b' i) / 2) : EssentiallySelfAdjointOn (polyGaussCoreT a k) (shiftedHMatOp a k A b b')
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticDegenerate.shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium`.

-- Generated from ChapterShiftedQuadraticDegenerate.lean — theorem BookProof.ShiftedQuadraticDegenerate.shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_33.hex_5e.Def_ChapterStoneEigenflow
import Mathlib
import Definitions.hex_3a.hex_3f.Def_ChapterShiftedQuadraticDegenerate
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.HermiteProductCore
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadraticDegenerate



open MeasureTheory MvPolynomial Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HyperbolicQuadratic
open BookProof.QuadraticRotation
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic
open BookProof.ShiftedQuadraticMatrix
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.StoneEigenflow

noncomputable section

variable {d : ℕ}

theorem BookProof.ShiftedQuadraticDegenerate.shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (b b' : Fin d → ℝ) (a k : Vd d)
    (ha : ∀ i, ∑ j, A i j * a j = -2 * b i)
    (hk : ∀ i, ∑ j, A i j * k j = -(b' i) / 2) :
    EssentiallySelfAdjointOn (polyGaussCoreT a k) (shiftedHMatOp a k A b b') := by sorry

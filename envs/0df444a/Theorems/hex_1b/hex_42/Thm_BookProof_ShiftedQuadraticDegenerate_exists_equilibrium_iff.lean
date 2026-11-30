-- Prove2me | Theorems.hex_1b.hex_42.Thm_BookProof_ShiftedQuadraticDegenerate_exists_equilibrium_iff
-- name    : BookProof.ShiftedQuadraticDegenerate.exists_equilibrium_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:25:01.270367+00:00
-- url     : https://prove2.me/theorems/1b4274f7-1b27-4c16-a757-f6a3b6cf58f5
-- title:
--   `BookProof.ShiftedQuadraticDegenerate.exists_equilibrium_iff` {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (w : Fin d → ℝ) : (∃ a : Fin d → ℝ, ∀ i, ∑ j, A i j * a j = w i) ↔
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticDegenerate`.
--
--   `BookProof.ShiftedQuadraticDegenerate.exists_equilibrium_iff` {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (w : Fin d → ℝ) : (∃ a : Fin d → ℝ, ∀ i, ∑ j, A i j * a j = w i) ↔ ∀ v : Fin d → ℝ, (∀ i, ∑ j, A i j * v j = 0) → ∑ i, w i * v i = 0
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticDegenerate.exists_equilibrium_iff`.

-- Generated from ChapterShiftedQuadraticDegenerate.lean — theorem BookProof.ShiftedQuadraticDegenerate.exists_equilibrium_iff
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_33.hex_5e.Def_ChapterStoneEigenflow
import Mathlib
import Definitions.hex_3a.hex_3f.Def_ChapterShiftedQuadraticDegenerate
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

theorem BookProof.ShiftedQuadraticDegenerate.exists_equilibrium_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (w : Fin d → ℝ) :
    (∃ a : Fin d → ℝ, ∀ i, ∑ j, A i j * a j = w i)
      ↔ ∀ v : Fin d → ℝ, (∀ i, ∑ j, A i j * v j = 0) → ∑ i, w i * v i = 0 := by sorry

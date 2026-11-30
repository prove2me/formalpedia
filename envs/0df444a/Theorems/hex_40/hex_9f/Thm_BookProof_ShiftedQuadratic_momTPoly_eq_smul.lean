-- Prove2me | Theorems.hex_40.hex_9f.Thm_BookProof_ShiftedQuadratic_momTPoly_eq_smul
-- name    : BookProof.ShiftedQuadratic.momTPoly_eq_smul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:43:34.534287+00:00
-- url     : https://prove2.me/theorems/409f4b46-c3ab-4de8-8a4a-8a03628953ff
-- title:
--   `BookProof.ShiftedQuadratic.momTPoly_eq_smul` (k : Vd d) (i : Fin d) (p : MvPolynomial (Fin d) ℂ) : momTPoly k i p = (-Complex.I) • dPolyT k i p
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticEsa`.
--
--   `BookProof.ShiftedQuadratic.momTPoly_eq_smul` (k : Vd d) (i : Fin d) (p : MvPolynomial (Fin d) ℂ) : momTPoly k i p = (-Complex.I) • dPolyT k i p
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadratic.momTPoly_eq_smul`.

-- Generated from ChapterShiftedQuadraticEsa.lean — theorem BookProof.ShiftedQuadratic.momTPoly_eq_smul
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.HermiteProductCore
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic



open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic
open BookProof.ShiftedHermiteCore
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ShiftedQuadratic.momTPoly_eq_smul (k : Vd d) (i : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    momTPoly k i p = (-Complex.I) • dPolyT k i p := by sorry

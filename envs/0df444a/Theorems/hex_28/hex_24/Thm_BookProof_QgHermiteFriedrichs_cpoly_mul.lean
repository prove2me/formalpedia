-- Prove2me | Theorems.hex_28.hex_24.Thm_BookProof_QgHermiteFriedrichs_cpoly_mul
-- name    : BookProof.QgHermiteFriedrichs.cpoly_mul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-12T19:04:04.226969+00:00
-- url     : https://prove2.me/theorems/2824ef3d-5c1a-42a0-a0c0-9dd8ae50c18f
-- title:
--   The Lean 4 theorem `cpoly_mul` in the `ChapterQgHermiteFriedrichs` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `cpoly_mul` in the `ChapterQgHermiteFriedrichs` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterQgHermiteFriedrichs.lean

-- Generated from ChapterQgHermiteFriedrichs.lean — theorem BookProof.QgHermiteFriedrichs.cpoly_mul
import Mathlib
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
open BookProof.QgHermiteFriedrichs







open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.Starobinsky
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.FriedrichsExtension

noncomputable section

variable {d : ℕ}

theorem BookProof.QgHermiteFriedrichs.cpoly_mul (p q : MvPolynomial (Fin d) ℂ) :
    cpoly (p * q) = cpoly p * cpoly q := by sorry

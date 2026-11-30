-- Prove2me | Theorems.hex_36.hex_5e.Thm_BookProof_HermiteExpWall_gaussMoment_even_mono
-- name    : BookProof.HermiteExpWall.gaussMoment_even_mono
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:09:07.826621+00:00
-- url     : https://prove2.me/theorems/365e10a9-4463-424e-a0fd-192591a2a1d4
-- title:
--   `BookProof.HermiteExpWall.gaussMoment_even_mono` {m n : ℕ} (h : m ≤ n) : gaussMoment (2 * m) ≤ gaussMoment (2 * n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteExpWall`.
--
--   `BookProof.HermiteExpWall.gaussMoment_even_mono` {m n : ℕ} (h : m ≤ n) : gaussMoment (2 * m) ≤ gaussMoment (2 * n)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteExpWall.gaussMoment_even_mono`.

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.gaussMoment_even_mono
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

theorem BookProof.HermiteExpWall.gaussMoment_even_mono {m n : ℕ} (h : m ≤ n) :
    gaussMoment (2 * m) ≤ gaussMoment (2 * n) := by sorry

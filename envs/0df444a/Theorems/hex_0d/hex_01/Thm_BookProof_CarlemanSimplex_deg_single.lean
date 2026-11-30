-- Prove2me | Theorems.hex_0d.hex_01.Thm_BookProof_CarlemanSimplex_deg_single
-- name    : BookProof.CarlemanSimplex.deg_single
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-07T22:44:57.850521+00:00
-- url     : https://prove2.me/theorems/0d015ecc-0ca2-42ee-9ef9-b91c3f6bbf46
-- title:
--   `BookProof.CarlemanSimplex.deg_single` (i : Fin d) (k : ℕ) : deg (Finsupp.single i k) = k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCarlemanSimplex`.
--
--   `BookProof.CarlemanSimplex.deg_single` (i : Fin d) (k : ℕ) : deg (Finsupp.single i k) = k
--
--   Formalization note: Lean 4 identifier `BookProof.CarlemanSimplex.deg_single`.

-- Generated from ChapterCarlemanSimplex.lean — theorem BookProof.CarlemanSimplex.deg_single
import Definitions.hex_81.hex_6a.Def_ChapterHermiteCarlemanEsaPromoted
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Mathlib
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.CarlemanSimplex



open Finset
open BookProof.HermiteCarleman BookProof.CarlemanTwoStep

noncomputable section

variable {d : ℕ}

theorem BookProof.CarlemanSimplex.deg_single (i : Fin d) (k : ℕ) : deg (Finsupp.single i k) = k := by sorry

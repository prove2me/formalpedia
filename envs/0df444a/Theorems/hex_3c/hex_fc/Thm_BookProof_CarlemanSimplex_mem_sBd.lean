-- Prove2me | Theorems.hex_3c.hex_fc.Thm_BookProof_CarlemanSimplex_mem_sBd
-- name    : BookProof.CarlemanSimplex.mem_sBd
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-07T22:45:37.724291+00:00
-- url     : https://prove2.me/theorems/3cfca215-0908-4d47-8054-6069ab036a30
-- title:
--   `BookProof.CarlemanSimplex.mem_sBd` {d N k : ℕ} {a : Fin d →₀ ℕ} : a ∈ sBd d N k ↔ deg a ≤ N ∧ N < deg a + k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCarlemanSimplex`.
--
--   `BookProof.CarlemanSimplex.mem_sBd` {d N k : ℕ} {a : Fin d →₀ ℕ} : a ∈ sBd d N k ↔ deg a ≤ N ∧ N < deg a + k
--
--   Formalization note: Lean 4 identifier `BookProof.CarlemanSimplex.mem_sBd`.

-- Generated from ChapterCarlemanSimplex.lean — theorem BookProof.CarlemanSimplex.mem_sBd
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

theorem BookProof.CarlemanSimplex.mem_sBd {d N k : ℕ} {a : Fin d →₀ ℕ} :
    a ∈ sBd d N k ↔ deg a ≤ N ∧ N < deg a + k := by sorry

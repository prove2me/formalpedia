-- Prove2me | Theorems.hex_21.hex_2f.Thm_BookProof_HermiteStrichartzQG_hermiteCoreOp_symmetric
-- name    : BookProof.HermiteStrichartzQG.hermiteCoreOp_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T15:48:09.026998+00:00
-- url     : https://prove2.me/theorems/212f47a7-3896-4c81-b345-c5cf030df19e
-- title:
--   `BookProof.HermiteStrichartzQG.hermiteCoreOp_symmetric` (lam : ℕ → ℝ) : SymmetricOn hermiteCore (hermiteCoreOp lam)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterStrichartzHermiteQG`.
--
--   `BookProof.HermiteStrichartzQG.hermiteCoreOp_symmetric` (lam : ℕ → ℝ) : SymmetricOn hermiteCore (hermiteCoreOp lam)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteStrichartzQG.hermiteCoreOp_symmetric`.

-- Generated from ChapterStrichartzHermiteQG.lean — theorem BookProof.HermiteStrichartzQG.hermiteCoreOp_symmetric
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Mathlib
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.HermiteStrichartzQG



open MeasureTheory BookProof.HermiteCore BookProof.FarisLavine
open BookProof.QuantumGravityDensitized

theorem BookProof.HermiteStrichartzQG.hermiteCoreOp_symmetric (lam : ℕ → ℝ) :
    SymmetricOn hermiteCore (hermiteCoreOp lam) := by sorry

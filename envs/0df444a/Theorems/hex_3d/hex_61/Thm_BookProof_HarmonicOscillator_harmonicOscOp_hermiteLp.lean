-- Prove2me | Theorems.hex_3d.hex_61.Thm_BookProof_HarmonicOscillator_harmonicOscOp_hermiteLp
-- name    : BookProof.HarmonicOscillator.harmonicOscOp_hermiteLp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:16:10.474775+00:00
-- url     : https://prove2.me/theorems/3d6197ae-9aa2-47f9-821f-5a7f261b0428
-- title:
--   `BookProof.HarmonicOscillator.harmonicOscOp_hermiteLp` (n : ℕ) : harmonicOscOp ⟨hermiteLp n, hermiteLp_mem_hermiteCore n⟩ = ((harmonicSymbol n : ℂ)) • hermiteLp n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHarmonicOscillatorEsa`.
--
--   `BookProof.HarmonicOscillator.harmonicOscOp_hermiteLp` (n : ℕ) : harmonicOscOp ⟨hermiteLp n, hermiteLp_mem_hermiteCore n⟩ = ((harmonicSymbol n : ℂ)) • hermiteLp n
--
--   Formalization note: Lean 4 identifier `BookProof.HarmonicOscillator.harmonicOscOp_hermiteLp`.

-- Generated from ChapterHarmonicOscillatorEsa.lean — theorem BookProof.HarmonicOscillator.harmonicOscOp_hermiteLp
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_a9.hex_d3.Def_ChapterHarmonicOscillatorEsa
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Theorems.hex_04.hex_39.Thm_BookProof_HermiteStrichartzQG_hermiteLp_mem_hermiteCore
open BookProof.HermiteCore
open BookProof.HarmonicOscillator



open MeasureTheory Polynomial BookProof.HermiteCore BookProof.HermiteStrichartzQG
open BookProof.FarisLavine

theorem BookProof.HarmonicOscillator.harmonicOscOp_hermiteLp (n : ℕ) :
    harmonicOscOp ⟨hermiteLp n, hermiteLp_mem_hermiteCore n⟩
      = ((harmonicSymbol n : ℂ)) • hermiteLp n := by sorry

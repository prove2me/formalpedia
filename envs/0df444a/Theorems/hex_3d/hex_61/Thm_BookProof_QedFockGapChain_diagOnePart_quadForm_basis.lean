-- Prove2me | Theorems.hex_3d.hex_61.Thm_BookProof_QedFockGapChain_diagOnePart_quadForm_basis
-- name    : BookProof.QedFockGapChain.diagOnePart_quadForm_basis
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T23:38:20.515562+00:00
-- url     : https://prove2.me/theorems/3d610093-2ef2-455e-8c0f-340169d0679e
-- title:
--   `BookProof.QedFockGapChain.diagOnePart_quadForm_basis` (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) (k : ℕ) : quadForm ((finiteModeDomain b).subtype.comp (diagOnePart b w)) (modeBasis b k)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQedFockGapChain`.
--
--   `BookProof.QedFockGapChain.diagOnePart_quadForm_basis` (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) (k : ℕ) : quadForm ((finiteModeDomain b).subtype.comp (diagOnePart b w)) (modeBasis b k) = w k
--
--   Formalization note: Lean 4 identifier `BookProof.QedFockGapChain.diagOnePart_quadForm_basis`.

-- Generated from ChapterQedFockGapChain.lean — theorem BookProof.QedFockGapChain.diagOnePart_quadForm_basis
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_50.hex_87.Def_ChapterQedFockGapChain
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
open BookProof.HermiteGalerkin


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FarisLavine
open BookProof.HermiteGalerkin BookProof.HermiteCore
open BookProof.YangMillsFriedrichs
open MeasureTheory
open BookProof.FockDiagonalGapChain


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.QedFockGapChain.diagOnePart_quadForm_basis (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) (k : ℕ) :
    quadForm ((finiteModeDomain b).subtype.comp (diagOnePart b w)) (modeBasis b k) = w k := by sorry

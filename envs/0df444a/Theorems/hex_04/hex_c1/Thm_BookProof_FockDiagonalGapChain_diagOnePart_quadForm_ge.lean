-- Prove2me | Theorems.hex_04.hex_c1.Thm_BookProof_FockDiagonalGapChain_diagOnePart_quadForm_ge
-- name    : BookProof.FockDiagonalGapChain.diagOnePart_quadForm_ge
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-30T22:42:58.673952+00:00
-- url     : https://prove2.me/theorems/04c1c1c2-d8df-43c1-88ed-392e8e560df3
-- title:
--   `BookProof.FockDiagonalGapChain.diagOnePart_quadForm_ge` (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) {m : ℝ} (hw : ∀ k, m ≤ w k) (x : finiteModeDomain b) : m * ‖(x : F)‖ ^ 2 ≤...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockDiagonalGapChain`.
--
--   `BookProof.FockDiagonalGapChain.diagOnePart_quadForm_ge` (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) {m : ℝ} (hw : ∀ k, m ≤ w k) (x : finiteModeDomain b) : m * ‖(x : F)‖ ^ 2 ≤ quadForm ((finiteModeDomain b).subtype.comp (diagOnePart b w)) x
--
--   Formalization note: Lean 4 identifier `BookProof.FockDiagonalGapChain.diagOnePart_quadForm_ge`.

-- Generated from ChapterFockDiagonalGapChain.lean — theorem BookProof.FockDiagonalGapChain.diagOnePart_quadForm_ge
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_d3.hex_7f.Def_ChapterScalaronFockGapChain
import Mathlib
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
open BookProof.HermiteGalerkin
open BookProof.HermiteProductCore


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockCubicQuarticStability BookProof.FockCubicUnbounded
open BookProof.FockInteractionStability
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HermiteGalerkin
open BookProof.HermiteCore
open Module


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.FockDiagonalGapChain.diagOnePart_quadForm_ge (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) {m : ℝ}
    (hw : ∀ k, m ≤ w k) (x : finiteModeDomain b) :
    m * ‖(x : F)‖ ^ 2
      ≤ quadForm ((finiteModeDomain b).subtype.comp (diagOnePart b w)) x := by sorry

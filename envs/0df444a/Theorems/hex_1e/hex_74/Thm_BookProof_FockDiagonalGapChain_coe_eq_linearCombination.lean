-- Prove2me | Theorems.hex_1e.hex_74.Thm_BookProof_FockDiagonalGapChain_coe_eq_linearCombination
-- name    : BookProof.FockDiagonalGapChain.coe_eq_linearCombination
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-30T22:42:49.66848+00:00
-- url     : https://prove2.me/theorems/1e746bed-5286-4c55-9956-4a5182cedabb
-- title:
--   `BookProof.FockDiagonalGapChain.coe_eq_linearCombination` (b : HilbertBasis ℕ ℂ F) (x : finiteModeDomain b) : (x : F) = Finsupp.linearCombination ℂ (⇑b) ((modeBasis b).repr x)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockDiagonalGapChain`.
--
--   `BookProof.FockDiagonalGapChain.coe_eq_linearCombination` (b : HilbertBasis ℕ ℂ F) (x : finiteModeDomain b) : (x : F) = Finsupp.linearCombination ℂ (⇑b) ((modeBasis b).repr x)
--
--   Formalization note: Lean 4 identifier `BookProof.FockDiagonalGapChain.coe_eq_linearCombination`.

-- Generated from ChapterFockDiagonalGapChain.lean — theorem BookProof.FockDiagonalGapChain.coe_eq_linearCombination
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
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
open BookProof.HermiteGalerkin


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockCubicQuarticStability BookProof.FockCubicUnbounded
open BookProof.FockInteractionStability
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HermiteGalerkin
open BookProof.HermiteCore
open Module


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.FockDiagonalGapChain.coe_eq_linearCombination (b : HilbertBasis ℕ ℂ F) (x : finiteModeDomain b) :
    (x : F) = Finsupp.linearCombination ℂ (⇑b) ((modeBasis b).repr x) := by sorry

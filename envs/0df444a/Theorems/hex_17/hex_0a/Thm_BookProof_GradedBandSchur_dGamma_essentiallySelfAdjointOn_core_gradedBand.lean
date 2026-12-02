-- Prove2me | Theorems.hex_17.hex_0a.Thm_BookProof_GradedBandSchur_dGamma_essentiallySelfAdjointOn_core_gradedBand
-- name    : BookProof.GradedBandSchur.dGamma_essentiallySelfAdjointOn_core_gradedBand
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T16:41:25.443858+00:00
-- url     : https://prove2.me/theorems/170a52f4-6e6e-4b75-a299-97aebdf8ec94
-- title:
--   `BookProof.GradedBandSchur.dGamma_essentiallySelfAdjointOn_core_gradedBand` (hC : 0 ≤ C) (hherm : IsHermCol col) (hcard : ∀ k, (col k).support.card ≤ M) (hband : ∀ k, ∀ j ∈ (col k)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterGradedBandSchurEsa`.
--
--   `BookProof.GradedBandSchur.dGamma_essentiallySelfAdjointOn_core_gradedBand` (hC : 0 ≤ C) (hherm : IsHermCol col) (hcard : ∀ k, (col k).support.card ≤ M) (hband : ∀ k, ∀ j ∈ (col k).support, ((deg j : ℤ) - (deg k : ℤ)).natAbs ≤ D) (hent : ∀ k j, ‖(col k) j‖ ≤ C * ((deg k : ℝ) + 1)) : EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp col)
--
--   Formalization note: Lean 4 identifier `BookProof.GradedBandSchur.dGamma_essentiallySelfAdjointOn_core_gradedBand`.

-- Generated from ChapterGradedBandSchurEsa.lean — theorem BookProof.GradedBandSchur.dGamma_essentiallySelfAdjointOn_core_gradedBand
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
open BookProof.FockSecondQuantization
open BookProof.GradedBandSchur



open BookProof.FockSecondQuantization BookProof.FockSchur BookProof.FockWeightedSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow

noncomputable section

variable {col : ℕ → (ℕ →₀ ℂ)} {deg : ℕ → ℕ} {D M : ℕ} {C : ℝ}

theorem BookProof.GradedBandSchur.dGamma_essentiallySelfAdjointOn_core_gradedBand (hC : 0 ≤ C) (hherm : IsHermCol col)
    (hcard : ∀ k, (col k).support.card ≤ M)
    (hband : ∀ k, ∀ j ∈ (col k).support, ((deg j : ℤ) - (deg k : ℤ)).natAbs ≤ D)
    (hent : ∀ k j, ‖(col k) j‖ ≤ C * ((deg k : ℝ) + 1)) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp col) := by sorry

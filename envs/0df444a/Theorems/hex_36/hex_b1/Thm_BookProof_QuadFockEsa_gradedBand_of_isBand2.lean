-- Prove2me | Theorems.hex_36.hex_b1.Thm_BookProof_QuadFockEsa_gradedBand_of_isBand2
-- name    : BookProof.QuadFockEsa.gradedBand_of_isBand2
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T21:07:29.073757+00:00
-- url     : https://prove2.me/theorems/36b1f1cf-0d0a-45ed-b418-8c55a66f42c4
-- title:
--   `BookProof.QuadFockEsa.gradedBand_of_isBand2` (e : ℕ ≃ (Fin d →₀ ℕ)) {T : Module.End ℂ (MvPolynomial (Fin d) ℂ)} (h : IsBand2 T) : ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ (∀ k,...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuadraticFockEsa`.
--
--   `BookProof.QuadFockEsa.gradedBand_of_isBand2` (e : ℕ ≃ (Fin d →₀ ℕ)) {T : Module.End ℂ (MvPolynomial (Fin d) ℂ)} (h : IsBand2 T) : ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ (∀ k, (hermCol e T k).support.card ≤ M) ∧ (∀ k, ∀ j ∈ (hermCol e T k).support, (((e j).degree : ℤ) - ((e k).degree : ℤ)).natAbs ≤ 2) ∧ (∀ k j, ‖hermCol e T k j‖ ≤ C * (((e k).degree : ℝ) + 1))
--
--   Formalization note: Lean 4 identifier `BookProof.QuadFockEsa.gradedBand_of_isBand2`.

-- Generated from ChapterQuadraticFockEsa.lean — theorem BookProof.QuadFockEsa.gradedBand_of_isBand2
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_a5.hex_9c.Def_ChapterGradedBandSchurEsa
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
open BookProof.HermiteBand
open BookProof.QuadFockEsa



open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.GradedBandSchur
open BookProof.FockSecondQuantization BookProof.NavierStokesFlow
open BookProof.HermiteGalerkin BookProof.FarisLavine
open BookProof.YangMillsHermite BookProof.FullQuadratic
open BookProof.NavierStokesFlow.DifferentialL2

noncomputable section

variable {d : ℕ}

theorem BookProof.QuadFockEsa.gradedBand_of_isBand2 (e : ℕ ≃ (Fin d →₀ ℕ))
    {T : Module.End ℂ (MvPolynomial (Fin d) ℂ)} (h : IsBand2 T) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      (∀ k, (hermCol e T k).support.card ≤ M) ∧
      (∀ k, ∀ j ∈ (hermCol e T k).support,
        (((e j).degree : ℤ) - ((e k).degree : ℤ)).natAbs ≤ 2) ∧
      (∀ k j, ‖hermCol e T k j‖ ≤ C * (((e k).degree : ℝ) + 1)) := by sorry

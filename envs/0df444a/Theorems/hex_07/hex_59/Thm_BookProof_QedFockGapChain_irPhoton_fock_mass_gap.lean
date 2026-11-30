-- Prove2me | Theorems.hex_07.hex_59.Thm_BookProof_QedFockGapChain_irPhoton_fock_mass_gap
-- name    : BookProof.QedFockGapChain.irPhoton_fock_mass_gap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:52:13.674356+00:00
-- url     : https://prove2.me/theorems/0759db66-2819-44a5-b361-14c28d40cdfd
-- title:
--   `BookProof.QedFockGapChain.irPhoton_fock_mass_gap` {mu : ℝ} (hmu : 0 < mu) (p : ℕ → ℝ) : (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock), IsPositiveSelfAdjointExtension (dGammaOp
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQedFockGapChain`.
--
--   `BookProof.QedFockGapChain.irPhoton_fock_mass_gap` {mu : ℝ} (hmu : 0 < mu) (p : ℕ → ℝ) : (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock), IsPositiveSelfAdjointExtension (dGammaOp (opCol hermiteBasis (diagOnePart hermiteBasis (irPhotonDispersion mu p)))) A) ∧ dGamma (opCol hermiteBasis (diagOnePart hermiteBasis (irPhotonDispersion mu p))) vac = 0 ∧ (∀ u : FockAlg, u 0 = 0 → mu * ‖toLp u‖ ^ 2 ≤ (inner ℂ (toLp u) (toLp (dGamma (opCol hermiteBasis (diagOnePart hermiteBasis (irPhotonDispersion mu p))) u)) : ℂ).re) ∧ ∀ u : FockAlg, u 0 = 0 → u ≠ 0 → 0 < (inner ℂ (toLp u) (toLp (dGamma (opCol hermiteBasis (diagOnePart hermiteBasis (irPhotonDispersion mu p))) u)) : ℂ).re
--
--   Formalization note: Lean 4 identifier `BookProof.QedFockGapChain.irPhoton_fock_mass_gap`.

-- Generated from ChapterQedFockGapChain.lean — theorem BookProof.QedFockGapChain.irPhoton_fock_mass_gap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Mathlib
import Definitions.hex_50.hex_87.Def_ChapterQedFockGapChain
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.HermiteCore
open BookProof.YangMillsFriedrichs


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FarisLavine
open BookProof.HermiteGalerkin BookProof.HermiteCore
open BookProof.YangMillsFriedrichs
open MeasureTheory
open BookProof.FockDiagonalGapChain


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.QedFockGapChain.irPhoton_fock_mass_gap {mu : ℝ} (hmu : 0 < mu) (p : ℕ → ℝ) :
    (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
        IsPositiveSelfAdjointExtension
          (dGammaOp (opCol hermiteBasis
            (diagOnePart hermiteBasis (irPhotonDispersion mu p)))) A) ∧
      dGamma (opCol hermiteBasis (diagOnePart hermiteBasis (irPhotonDispersion mu p))) vac
          = 0 ∧
      (∀ u : FockAlg, u 0 = 0 →
        mu * ‖toLp u‖ ^ 2
          ≤ (inner ℂ (toLp u) (toLp (dGamma
              (opCol hermiteBasis
                (diagOnePart hermiteBasis (irPhotonDispersion mu p))) u)) : ℂ).re) ∧
      ∀ u : FockAlg, u 0 = 0 → u ≠ 0 →
        0 < (inner ℂ (toLp u) (toLp (dGamma
            (opCol hermiteBasis
              (diagOnePart hermiteBasis (irPhotonDispersion mu p))) u)) : ℂ).re := by sorry

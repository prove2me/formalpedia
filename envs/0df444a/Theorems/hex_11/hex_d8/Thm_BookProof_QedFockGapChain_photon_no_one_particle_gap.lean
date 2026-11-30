-- Prove2me | Theorems.hex_11.hex_d8.Thm_BookProof_QedFockGapChain_photon_no_one_particle_gap
-- name    : BookProof.QedFockGapChain.photon_no_one_particle_gap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:51:54.634395+00:00
-- url     : https://prove2.me/theorems/11d851df-6b9c-4c6c-b1e0-05b84460799a
-- title:
--   `BookProof.QedFockGapChain.photon_no_one_particle_gap` {p : ℕ → ℝ} (hIR : ∀ ε : ℝ, 0 < ε → ∃ k, |p k| < ε) {m : ℝ} (hm : 0 < m) : ∃ x : finiteModeDomain hermiteBasis, (x :...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQedFockGapChain`.
--
--   `BookProof.QedFockGapChain.photon_no_one_particle_gap` {p : ℕ → ℝ} (hIR : ∀ ε : ℝ, 0 < ε → ∃ k, |p k| < ε) {m : ℝ} (hm : 0 < m) : ∃ x : finiteModeDomain hermiteBasis, (x : Lp ℂ 2 (volume : Measure ℝ)) ≠ 0 ∧ quadForm ((finiteModeDomain hermiteBasis).subtype.comp (diagOnePart hermiteBasis (photonDispersion p))) x < m * ‖(x : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.QedFockGapChain.photon_no_one_particle_gap`.

-- Generated from ChapterQedFockGapChain.lean — theorem BookProof.QedFockGapChain.photon_no_one_particle_gap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_50.hex_87.Def_ChapterQedFockGapChain
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
open BookProof.HermiteCore
open BookProof.HermiteGalerkin


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FarisLavine
open BookProof.HermiteGalerkin BookProof.HermiteCore
open BookProof.YangMillsFriedrichs
open MeasureTheory
open BookProof.FockDiagonalGapChain


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.QedFockGapChain.photon_no_one_particle_gap {p : ℕ → ℝ} (hIR : ∀ ε : ℝ, 0 < ε → ∃ k, |p k| < ε)
    {m : ℝ} (hm : 0 < m) :
    ∃ x : finiteModeDomain hermiteBasis, (x : Lp ℂ 2 (volume : Measure ℝ)) ≠ 0 ∧
      quadForm ((finiteModeDomain hermiteBasis).subtype.comp
          (diagOnePart hermiteBasis (photonDispersion p))) x
        < m * ‖(x : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 := by sorry

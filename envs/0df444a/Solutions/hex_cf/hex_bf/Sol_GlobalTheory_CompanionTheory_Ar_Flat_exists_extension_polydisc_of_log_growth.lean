-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_extension_polydisc_of_log_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:07:23.786071+00:00
-- url     : https://prove2.me/submissions/8334a211-823b-4b47-a952-fd4daab832be

import Mathlib
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
import Definitions.hex_17.hex_74.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainUnitaryTriangular
import Theorems.hex_80.hex_3d.Thm_GlobalTheory_HasLogGrowth_exists_differentiableOn_extension
import Theorems.hex_03.hex_84.Thm_GlobalTheory_IsLogBoundedScalar_mono
import Theorems.hex_95.hex_d9.Thm_GlobalTheory_IsLogBounded_mono
import Theorems.hex_85.hex_39.Thm_GlobalTheory_notMem_coordDivisor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution :
    ∀ (n : ℕ) (S : Finset (Fin n)) (φ : (Fin n → ℂ) → ℂ) (ρ C : ℝ) (N : ℕ), 0 < ρ →
      DifferentiableOn ℂ φ {z ∈ ball (0 : Fin n → ℂ) ρ | ∀ i ∈ S, z i ≠ 0} →
      (∀ z ∈ ball (0 : Fin n → ℂ) ρ, (∀ i ∈ S, z i ≠ 0) →
        ‖φ z‖ ≤ C * (1 + ∑ i ∈ S, |Real.log ‖z i‖|) ^ N) →
      ∃ ψ : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧
        ∀ z ∈ ball (0 : Fin n → ℂ) ρ, (∀ i ∈ S, z i ≠ 0) → ψ z = φ z := by
  intro n S φ ρ C N _ hφ hb
  have hg : HasLogGrowth S id (ball (0 : Fin n → ℂ) ρ) φ := fun K hK _ =>
    ⟨C, N, fun z hz hB => hb z (hK hz) (notMem_coordDivisor.1 hB)⟩
  obtain ⟨ψ, hψ, he⟩ := HasLogGrowth.exists_differentiableOn_extension isOpen_ball
    (hφ.mono fun z hz => ⟨hz.1, notMem_coordDivisor.1 hz.2⟩) hg
  exact ⟨ψ, hψ, fun z hz h0 => he ⟨hz, notMem_coordDivisor.2 h0⟩⟩
end GlobalTheory.CompanionTheory.Ar.Flat

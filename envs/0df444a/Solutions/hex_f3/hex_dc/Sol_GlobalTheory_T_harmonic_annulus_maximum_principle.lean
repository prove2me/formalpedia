-- Prove2me | solution 1 for GlobalTheory.T.harmonic_annulus_maximum_principle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:14:53.504097+00:00
-- url     : https://prove2.me/submissions/9ec9e35f-14ec-49b4-a7a2-c26bc649f710

import Mathlib
import Definitions.hex_77.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HarmonicAnnulusMaximumPrinciple
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_13.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HarmonicAnnulusMaximumPrincipleStatement
import Theorems.hex_83.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_PB_Flat_harmonic_annulus_le_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (h : ℂ → ℝ) (a b : ℝ), 0 < a → a < b → ContinuousOn h {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} → (∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → InnerProductSpace.HarmonicAt h z) → (∀ z : ℂ, (‖z‖ = a ∨ ‖z‖ = b) → h z ≤ 0) → ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → h z ≤ 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.Flat.harmonic_annulus_le_zero | exact GlobalTheory.CompanionTheory.Ar.PB.Flat.harmonic_annulus_le_zero | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.Flat.harmonic_annulus_le_zero <;> assumption)
end _root_.GlobalTheory.T

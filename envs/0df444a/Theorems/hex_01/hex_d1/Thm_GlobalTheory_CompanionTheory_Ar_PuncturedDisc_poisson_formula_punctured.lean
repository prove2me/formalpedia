-- Prove2me | Theorems.hex_01.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_PuncturedDisc_poisson_formula_punctured
-- name    : GlobalTheory.CompanionTheory.Ar.PuncturedDisc.poisson_formula_punctured
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:11:32.564162+00:00
-- url     : https://prove2.me/theorems/01d191c7-b073-45c8-b7fb-726885c841ee
-- title:
--   Punctured Disc: poisson formula punctured
-- statement:
--   The Punctured Disc construction uses the poisson formula punctured property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PoissonIntegralPuncturedDisc.lean#L86-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PoissonIntegralPuncturedDisc.lean#L86-L195

import Mathlib
import Definitions.hex_13.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HarmonicAnnulusMaximumPrincipleStatement
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_28.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PoissonIntegralPuncturedDisc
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PuncturedDisc

theorem GlobalTheory.CompanionTheory.Ar.PuncturedDisc.poisson_formula_punctured (f : ℂ → ℝ) (ρ R M : ℝ) (hρ : 0 < ρ) (hρR : ρ < R)
    (hH : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → InnerProductSpace.HarmonicAt f z)
    (hB : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → |f z| ≤ M) (w : ℂ) (hw0 : w ≠ 0) (hwρ : ‖w‖ < ρ) :
    ∫ t, pker ρ w t * f (circleMap 0 ρ t) ∂angMeas = f w := by sorry

-- Prove2me | Theorems.hex_19.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_subframe
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.logBound_subframe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:14.452662+00:00
-- url     : https://prove2.me/theorems/190e88ed-68df-5895-b020-b5ff71a21210
-- title:
--   Cusp: log Bound subframe
-- statement:
--   The Cusp construction uses the log Bound subframe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogBoundEventuallyBounds.lean#L186-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogBoundEventuallyBounds.lean#L186-L367

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_fa.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodMatrixLocalTrivialization
import Definitions.hex_b4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SubframeDetLogGrowth
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PAnalyticDerivBound
import Definitions.hex_00.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PGramEntryDeriv
import Definitions.hex_f5.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PInvEntryBound
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
open GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder

theorem GlobalTheory.CompanionTheory.Ar.Cusp.logBound_subframe : ∀ (n a g m : ℕ) (Λ : Type) [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ) (u : Fin m → (Fin n → ℂ) → Fin g → ℂ) (Γ : (Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ), (∀ i, DifferentiableOn ℂ (u i) (Metric.ball 0 1)) → LinearIndependent ℂ (fun i => u i 0) → (∀ z i j, Γ z i j = Real.pi * (u j z ⬝ᵥ L.H z *ᵥ star (u i z))) → ∃ ρ c C : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < C ∧ ∀ z ∈ Flat.punct n a ρ, ((Γ z)⁻¹ - (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef ∧ (((C * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖z i‖ ^ 2) else 0) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - (Γ z)⁻¹).PosSemidef ∧ ∀ p q, ‖fderiv ℝ (fun t => Γ t p q) z‖ ≤ C * Real.exp ((Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖z i‖ ^ 2) else 0) / 2) := by sorry

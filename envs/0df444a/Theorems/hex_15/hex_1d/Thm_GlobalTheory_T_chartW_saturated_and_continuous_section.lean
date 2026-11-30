-- Prove2me | Theorems.hex_15.hex_1d.Thm_GlobalTheory_T_chartW_saturated_and_continuous_section
-- name    : GlobalTheory.T.chartW_saturated_and_continuous_section
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:27:45.127135+00:00
-- url     : https://prove2.me/theorems/151da387-3250-5799-82a9-f92e61d80efe
-- title:
--   T: chart W saturated and continuous section
-- statement:
--   The T construction uses the chart W saturated and continuous section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartWSaturatedAndContinuousSectionStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartWSaturatedAndContinuousSectionStatement.lean#L14-L15

import Mathlib
import Definitions.hex_ab.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartWSaturatedAndContinuousSection
import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_1a.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartWSaturatedAndContinuousSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chartW_saturated_and_continuous_section : ∀ (n a g : ℕ) (Λ : Type) [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ) (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (c ρ : ℝ), IsChart L bas A T0 B c ρ → (∀ (x : Λ) (k : ℤ), k ≠ 0 → k • x ∈ chartW bas B → x ∈ chartW bas B) ∧ (∀ x ∈ chartW bas B, ContinuousAt (chartS bas A T0 x) 0 ∧ ∀ w ∈ logCover L.a_le, chartS bas A T0 x (expCover a w) = L.P w x) ∧ Function.Injective (chartPer bas A T0 B) ∧ Submodule.span ℂ (Set.range (chartPer bas A T0 B)) = ⊤ := by sorry

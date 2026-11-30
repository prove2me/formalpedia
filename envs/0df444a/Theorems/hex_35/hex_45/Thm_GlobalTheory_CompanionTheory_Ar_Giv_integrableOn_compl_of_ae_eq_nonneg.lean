-- Prove2me | Theorems.hex_35.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Giv_integrableOn_compl_of_ae_eq_nonneg
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.integrableOn_compl_of_ae_eq_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:52:11.578309+00:00
-- url     : https://prove2.me/theorems/3545bc98-c6d5-5f23-b5cd-2d3666a8a3f8
-- title:
--   Giv: integrable On compl of ae eq nonneg
-- statement:
--   The Giv construction uses the integrable On compl of ae eq nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedIntegralRegularizedConvergence.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedIntegralRegularizedConvergence.lean#L39-L48

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_2d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DominatedConvergenceExhaustionStatement
import Definitions.hex_4f.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailLogBoundLocalIntegrableStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_c7.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvDensOfOpen
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_14.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralRegularizedConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.integrableOn_compl_of_ae_eq_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (hE : MeasurableSet E) (f T : α → ℝ) (b : ℝ) (hT : Integrable T μ)
    (hT0 : ∀ᵐ y ∂μ, 0 ≤ T y) (hb : ∫ y, T y ∂μ ≤ b) (heq : ∀ᵐ y ∂μ, y ∉ E → f y = T y) :
    IntegrableOn f Eᶜ μ ∧ ∫ y in Eᶜ, f y ∂μ ≤ b := by sorry

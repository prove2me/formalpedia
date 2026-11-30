-- Prove2me | Theorems.hex_12.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailLogProducts
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.tailLogProducts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:57:28.876285+00:00
-- url     : https://prove2.me/theorems/127ef16c-6e8f-5439-b029-3fb70fddb53a
-- title:
--   Giv: tail Log Products
-- statement:
--   The Giv construction uses the tail Log Products property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedEnergyUniformBound.lean#L32-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedEnergyUniformBound.lean#L32-L100

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_25.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_TailBound
import Definitions.hex_d7.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Assembly
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
import Definitions.hex_02.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LemmaETailMass
import Definitions.hex_df.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit

theorem GlobalTheory.CompanionTheory.Ar.Giv.tailLogProducts : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (R : GroundTheory.Heights₂.Heights.Regular.RegChartData A) (Θ : LocPot X), IsPotential A Θ → IsPosPot A Θ → ∀ (P : Fin e → LocPot X) (C : ℝ), (∀ i, IsPotential A (P i)) → ∃ CE : ℝ, ∀ f : Fin e → X → ℝ, (∀ i, A.Smooth (f i)) → (∀ i, IsPsh A (P i + LocPot.ofFun (f i))) → (∀ i, ∀ x ∈ R.Yo, |f i x| ≤ C + C * Real.log (R.r x)) → (∀ i, ∀ x ∈ R.Yo, f i x ≤ C) → GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogBound A R.Yo R.r (fun i => P i + LocPot.ofFun (f i)) CE := by sorry

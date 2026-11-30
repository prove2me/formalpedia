-- Prove2me | Theorems.hex_0a.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_eventually_trunc_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.eventually_trunc_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:08.949166+00:00
-- url     : https://prove2.me/theorems/0aba0916-a93f-5ecf-ad7f-4206af140ca7
-- title:
--   Giv: eventually trunc eq
-- statement:
--   The Giv construction uses the eventually trunc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightTendstoC2.lean#L275-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightTendstoC2.lean#L275-L283

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_25.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_NormIteratedFDerivCompLeOfIsOpen
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_27.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open Metric Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (Mollifier molli shrink regMax coordDiv limsupExt)
open GroundTheory.Heights₂.Heights.AnalyticLimit
open GroundTheory.Heights₂.Heights.Regular (RegChartData PotentialCharts)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem GlobalTheory.CompanionTheory.Ar.Giv.eventually_trunc_eq (R : RegChartData A) {Kt : ℝ → ℝ} (hK : Tendsto Kt (𝓝[>] 0) atTop)
    (i : Fin R.N) {Q : Set (Fin D → ℂ)} (hQ : Q ⊆ (R.chart i).target \ coordDiv (R.S i))
    (hQc : IsCompact Q) : ∀ᶠ t in 𝓝[>] (0 : ℝ), EqOn (R.trunc (Kt t) i) (R.u i) Q := by sorry

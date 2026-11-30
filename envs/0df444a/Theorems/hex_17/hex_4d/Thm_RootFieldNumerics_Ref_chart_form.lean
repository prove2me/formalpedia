-- Prove2me | Theorems.hex_17.hex_4d.Thm_RootFieldNumerics_Ref_chart_form
-- name    : RootFieldNumerics.Ref.chart_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:45:16.135762+00:00
-- url     : https://prove2.me/theorems/174d2c45-6872-58f4-85e9-aa31ce1afb29
-- title:
--   Ref: chart form
-- statement:
--   The Ref construction uses the chart form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DivCycleEqZeroOfNotMemZ.lean#L126-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DivCycleEqZeroOfNotMemZ.lean#L126-L168

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_bf.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioDivisorSupportEq
import Definitions.hex_67.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembership
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_d5.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_DivCycleEqZeroOfNotMemZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
set_option linter.unusedSectionVars false
open ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]

theorem RootFieldNumerics.Ref.chart_form (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω}
    (hx : x ∈ chartRingZ y c) : ∃ e₀ : K → ℕ, ∀ e : K → ℕ, e₀ ≤ e → ∃ h : MRing ι, IsMultiHomog h e ∧
      aeval y h = x * ∏ k, y ⟨k, c k⟩ ^ e k := by sorry

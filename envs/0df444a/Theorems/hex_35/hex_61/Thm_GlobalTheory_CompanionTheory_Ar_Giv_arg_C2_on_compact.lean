-- Prove2me | Theorems.hex_35.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Giv_arg_C2_on_compact
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.arg_C2_on_compact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:07.478878+00:00
-- url     : https://prove2.me/theorems/3561f5d0-aa49-5874-99f7-ead36569e6cf
-- title:
--   Giv: arg C2 on compact
-- statement:
--   The Giv construction uses the arg C2 on compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightTendstoC2.lean#L285-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightTendstoC2.lean#L285-L339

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.arg_C2_on_compact (R : RegChartData A) (ρ : Mollifier D) {η : Fin R.N → X → ℝ} {Cη : ℝ}
    (hcut : R.IsCutoffFamily η Cη) {Kt e : ℝ → ℝ} (hK : Tendsto Kt (𝓝[>] 0) atTop)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (het : ∀ t, 0 < t → t ≤ e t) (i : Fin R.N) (a : Fin A.n)
    {L : Set (Fin D → ℂ)} (hL : IsCompact L)
    (hLs : L ⊆ (A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ R.mid i)) :
    ∃ U : Set (Fin D → ℂ), IsOpen U ∧ L ⊆ U ∧
      ContDiffOn ℝ 2 (fun y => R.ph ((A.chart a).symm y)) U ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiffOn ℝ 2 (fun y => R.phReg ρ (Kt t) t i ((A.chart a).symm y) +
        4 * e t * η i ((A.chart a).symm y)) U) ∧
      TendstoC2On (fun t y => R.phReg ρ (Kt t) t i ((A.chart a).symm y) +
        4 * e t * η i ((A.chart a).symm y)) (fun y => R.ph ((A.chart a).symm y)) L ∧
      ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ L,
        ‖fderiv ℝ (fun y' => R.phReg ρ (Kt t) t i ((A.chart a).symm y') +
            4 * e t * η i ((A.chart a).symm y')) y -
          fderiv ℝ (fun y' => R.ph ((A.chart a).symm y')) y‖ ≤ M * (t + e t) := by sorry

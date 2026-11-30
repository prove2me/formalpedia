-- Prove2me | Theorems.hex_03.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_IsReAn_congr
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.IsReAn.congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:17:54.619242+00:00
-- url     : https://prove2.me/theorems/039f8823-1a0e-4dfc-8ddd-fcdbdba23c7e
-- title:
--   Is Re An: congr
-- statement:
--   The Is Re An construction uses the congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCellMongeAmpereDensityConstant.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCellMongeAmpereDensityConstant.lean#L46-L49

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_1d.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCellMongeAmpereDensityConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
  ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
variable {Ψ : Type} [Fintype Ψ] {N e : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cmp.IsReAn.congr {z₀ : Fin e → ℂ} {f g : (Fin e → ℂ) → ℝ} (hf : IsReAn z₀ f) (h : g =ᶠ[𝓝 z₀] f) :
    IsReAn z₀ g := by sorry

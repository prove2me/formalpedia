-- Prove2me | Theorems.hex_19.hex_0d.Thm_PositivityTheory_Xgn_SmallPotentialLimit_defect_integrable
-- name    : PositivityTheory.Xgn.SmallPotentialLimit.defect_integrable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:04:36.559224+00:00
-- url     : https://prove2.me/theorems/190dc13e-21e3-5a35-ac8f-48df27cbdd0b
-- title:
--   Small Potential Limit: defect integrable
-- statement:
--   The Small Potential Limit construction uses the defect integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/PointsIntegralSmallLimit.lean#L75-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/PointsIntegralSmallLimit.lean#L75-L113

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SmallPotentialLimit
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {e : ℕ} {σ : Type} (S : AnSys e σ)

theorem PositivityTheory.Xgn.SmallPotentialLimit.defect_integrable (a : σ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ S.t₀) (Φ : Fin e → LocPot S.X)
    (hΦ : ∀ i, IsPotential S.A (Φ i)) : MIntegrable S.A Φ (fun y => S.ph a y - S.phT a t y) := by sorry

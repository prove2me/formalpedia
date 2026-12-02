-- Prove2me | Theorems.hex_32.hex_eb.Thm_PositivityTheory_Xgn_SmallPotentialLimit_pts_eq
-- name    : PositivityTheory.Xgn.SmallPotentialLimit.pts_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:41:01.346728+00:00
-- url     : https://prove2.me/theorems/32eb5a2e-72de-5aa8-ab8e-2ac65c84adde
-- title:
--   Small Potential Limit: pts eq
-- statement:
--   The Small Potential Limit construction uses the pts eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/PointsIntegralSmallLimit.lean#L261-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/PointsIntegralSmallLimit.lean#L261-L293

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {D : ℕ} {σ : Type} {S : AnSys D σ}
  {P : Ideal (MRing ι)} (Re : Realis S P)

theorem PositivityTheory.Xgn.SmallPotentialLimit.pts_eq (hE : ResExistsStatement) (a₀ : σ) (A : HermLine ι) (w : Fin D → σ) (hA : IsSmoothHerm A)
    (ha : A.a = (Re.ref a₀).a)
    (hph : ∀ x, Re.π x ∈ S.open' → Real.log (A.h (Re.R.lift x x)) =
      Real.log ((Re.ref a₀).h (Re.R.lift x x)) + S.ph a₀ (Re.π x))
    {t : ℝ} (h0 : 0 < t) (h1 : t ≤ S.t₀) :
    ptsIntegral P (pot fun j => Re.line (w j) t)
        (fun z => Real.log (A.h z) - Real.log ((Re.line a₀ t).h z)) =
      Re.deg * mInt S.A (fun i => S.potT (w i) t) (fun y => S.ph a₀ y - S.phT a₀ t y) := by sorry

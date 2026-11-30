-- Prove2me | Theorems.hex_18.hex_1e.Thm_PositivityTheory_Xgp_sq_dens_wcoef_eq
-- name    : PositivityTheory.Xgp.sq_dens.wcoef_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:22.925873+00:00
-- url     : https://prove2.me/theorems/181e3dbd-55d0-5f0a-b519-4f2981062133
-- title:
--   sq dens: wcoef eq
-- statement:
--   The sq dens construction uses the wcoef eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L340-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L340-L349

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
variable {d : ℕ} {σ : Type} [Fintype σ] {SY : AnSys (d + 1) σ} {a₀ : σ} {ε : σ → ℤ} (Q : AnSq SY a₀ ε)

theorem PositivityTheory.Xgp.sq_dens.wcoef_eq (c : σ → ℝ) (k i : ℕ) (hk : 1 ≤ k) (r : Fin (d + 2)) :
    Q.wcoef c k i r = if (r : ℕ) = 0 then Q.pull0 (fun a => (ε a : ℝ)) - Q.pull1 (fun a => (ε a : ℝ))
      else if (r : ℕ) = 1 then Q.pull1 (fun a => (ε a : ℝ))
      else if (r : ℕ) < 2 + 2 * i then Q.pull0 (fun a => (ε a : ℝ))
      else if (r : ℕ) < 2 * k then Q.pull1 (fun a => (ε a : ℝ)) else Q.pull0 c := by sorry

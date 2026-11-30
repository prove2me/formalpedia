-- Prove2me | Theorems.hex_3b.hex_d9.Thm_LevelTowerAlt_Conj_molli_star
-- name    : LevelTowerAlt.Conj.molli_star
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:34.125231+00:00
-- url     : https://prove2.me/theorems/3bd93fe0-9a61-5bdc-8f77-f7415cae37e1
-- title:
--   Conj: molli star
-- statement:
--   The Conj construction uses the molli star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TiedSettingSymmetricCharts.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TiedSettingSymmetricCharts.lean#L27-L43

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_b7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightDominatesEventuallyStatement
import Definitions.hex_37.hex_7e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedSettingSymmetricCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.Conj
open MeasureTheory Metric
open ReciprocityTheory.AnForm.A (Mollifier molli regMax)
open GroundTheory.Heights₂.Heights.Regular

theorem LevelTowerAlt.Conj.molli_star {n : ℕ} (ρ : Mollifier n) (hρ : ∀ v, ρ.toFun (star v) = ρ.toFun v) {t : ℝ} (ht : 0 < t)
    {u u' : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ} (h : ∀ v ∈ closedBall y t, u' (star v) = u v) :
    molli ρ t u' (star y) = molli ρ t u y := by sorry

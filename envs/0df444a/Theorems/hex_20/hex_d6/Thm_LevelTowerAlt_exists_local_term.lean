-- Prove2me | Theorems.hex_20.hex_d6.Thm_LevelTowerAlt_exists_local_term
-- name    : LevelTowerAlt.exists_local_term
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:23.584898+00:00
-- url     : https://prove2.me/theorems/20d61596-6bde-50e9-bf2b-ec6faadbd154
-- title:
--   Level Tower Alt: exists local term
-- statement:
--   The Level Tower Alt construction uses the exists local term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AdaptedChartsRegularization.lean#L235-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AdaptedChartsRegularization.lean#L235-L286

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_eb.hex_48.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdEqZeroIffCoordDiv
import Definitions.hex_44.hex_79.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SymmetricChartsCutoffFamily
import Definitions.hex_9a.hex_fb.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AdaptedChartsRegularization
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
open LevelTowerAlt
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M.PLAux (chartPush)
open scoped ContDiff
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
variable (M : XModel D) (P : PotentialCharts M.atlas) (S : Fin P.N → Finset (Fin D.n))

theorem LevelTowerAlt.exists_local_term (hA : Adapted M P S) {T : Finset (Fin D.n)} {g : (Fin D.n → ℂ) → (Σ k, J k) → ℂ}
    (hg : IsPiece D T g) (k : Fin P.N) {b : (Fin D.n → ℂ) → ℝ} (hbc : IsCompact (tsupport b))
    (hbt : tsupport b ⊆ (P.chart k).target) {y₀ : Fin D.n → ℂ} (hy₀ : y₀ ∈ Metric.ball (0 : Fin D.n → ℂ) 2) :
    ∃ q : (Fin D.n → ℂ) → ℝ, ContDiffAt ℝ ∞ q y₀ ∧ ∀ᶠ y in 𝓝 y₀, y ∉ coordDiv T →
      chartPush (P.chart k) b (M.proj (g y)) * ∑ i ∈ S k, Real.log (‖P.chart k (M.proj (g y)) i‖ ^ 2)⁻¹ =
        chartPush (P.chart k) b (M.proj (g y)) * (∑ i ∈ T, Real.log (‖y i‖ ^ 2)⁻¹ + q y) := by sorry

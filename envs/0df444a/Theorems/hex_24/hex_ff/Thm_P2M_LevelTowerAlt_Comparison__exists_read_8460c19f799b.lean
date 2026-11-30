-- Prove2me | Theorems.hex_24.hex_ff.Thm_P2M_LevelTowerAlt_Comparison__exists_read_8460c19f799b
-- name    : P2M_LevelTowerAlt_Comparison__exists_read_8460c19f799b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:36:14.910084+00:00
-- url     : https://prove2.me/theorems/24ffb54e-a7bf-5390-97e9-855b1620f1bd
-- title:
--   P2 M Level Tower Alt Comparison  exists read 8460c19f799b: P2 M Level Tower Alt Comparison  exists read 8460c19f799b
-- statement:
--   The P2 M Level Tower Alt Comparison  exists read 8460c19f799b construction uses the P2 M Level Tower Alt Comparison  exists read 8460c19f799b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/HoloMapProj.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/HoloMapProj.lean#L39-L56

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_c0.hex_81.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProjectionOfChartAnalyticStatement
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_eb.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgePotentialSmoothOffBoundaryStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_c0.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPositivePotentialDominatingStatement
import Definitions.hex_5f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactorStatement
import Definitions.hex_cd.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricSmoothStatement
import Definitions.hex_c0.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalHodgeMetricLogFormulaStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_f1.hex_c8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HoloMapProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type}
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W)

theorem P2M_LevelTowerAlt_Comparison__exists_read_8460c19f799b {z₀ : (Σ k, J k) → ℂ} (hz₀ : z₀ ∈ mcPts (mCoordIdeal D.y)) :
    ∃ (a : Fin D.nCharts) (T : ((Σ k, J k) → ℂ) → Fin D.n → ℂ), AnalyticAt ℂ T z₀ ∧ T z₀ ∈ Metric.ball 0 1 ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ mcPts (mCoordIdeal D.y) → T z ∈ Metric.ball 0 1 ∧ SameOrbit z ((D.chart a).γ (T z)) := by sorry

alias «LevelTowerAlt».«Comparison₂».«exists_read» := P2M_LevelTowerAlt_Comparison__exists_read_8460c19f799b

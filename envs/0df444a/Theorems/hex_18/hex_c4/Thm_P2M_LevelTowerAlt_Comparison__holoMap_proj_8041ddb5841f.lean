-- Prove2me | Theorems.hex_18.hex_c4.Thm_P2M_LevelTowerAlt_Comparison__holoMap_proj_8041ddb5841f
-- name    : P2M_LevelTowerAlt_Comparison__holoMap_proj_8041ddb5841f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:35:39.318135+00:00
-- url     : https://prove2.me/theorems/18c4870c-651f-57e2-93df-46c96c636030
-- title:
--   P2 M Level Tower Alt Comparison  holo Map proj 8041ddb5841f: P2 M Level Tower Alt Comparison  holo Map proj 8041ddb5841f
-- statement:
--   The P2 M Level Tower Alt Comparison  holo Map proj 8041ddb5841f construction uses the P2 M Level Tower Alt Comparison  holo Map proj 8041ddb5841f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/HoloMapProj.lean#L123-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/HoloMapProj.lean#L123-L149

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

theorem P2M_LevelTowerAlt_Comparison__holoMap_proj_8041ddb5841f (M : XModel D) {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (U : X → Set X)
    (hU : ∀ x, IsOpen (U x) ∧ x ∈ U x) (lv : X → X → (Σ k, J k) → ℂ) (hl : ∀ x p, A.HoloOn (U x) fun y => lv x y p)
    (hm : ∀ x, ∀ y ∈ U x, lv x y ∈ mcPts (mCoordIdeal D.y))
    (ho : ∀ x, ∀ y ∈ U x, M.proj (lv y y) = M.proj (lv x y)) : HoloMap A M.atlas fun x => M.proj (lv x x) := by sorry

alias «LevelTowerAlt».«Comparison₂».«holoMap_proj» := P2M_LevelTowerAlt_Comparison__holoMap_proj_8041ddb5841f

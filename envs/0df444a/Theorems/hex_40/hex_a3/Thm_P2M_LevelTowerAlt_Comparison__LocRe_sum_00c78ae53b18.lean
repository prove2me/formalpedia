-- Prove2me | Theorems.hex_40.hex_a3.Thm_P2M_LevelTowerAlt_Comparison__LocRe_sum_00c78ae53b18
-- name    : P2M_LevelTowerAlt_Comparison__LocRe_sum_00c78ae53b18
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:31.424208+00:00
-- url     : https://prove2.me/theorems/40a330fe-b457-5141-8aa0-c7d62636f120
-- title:
--   P2 M Level Tower Alt Comparison  Loc Re sum 00c78ae53b18: P2 M Level Tower Alt Comparison  Loc Re sum 00c78ae53b18
-- statement:
--   The P2 M Level Tower Alt Comparison  Loc Re sum 00c78ae53b18 construction uses the P2 M Level Tower Alt Comparison  Loc Re sum 00c78ae53b18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L60-L67

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
variable {e e' : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {A : FinHolAtlas e X} {A' : FinHolAtlas e' Z}

theorem P2M_LevelTowerAlt_Comparison__LocRe_sum_00c78ae53b18 {I : Type} (s : Finset I) {u : I → X → ℝ} {x : X} (h : ∀ i ∈ s, LocRe A (u i) x) :
    LocRe A (fun y => ∑ i ∈ s, u i y) x := by sorry

alias «LevelTowerAlt».«Comparison₂».«LocRe».«sum» := P2M_LevelTowerAlt_Comparison__LocRe_sum_00c78ae53b18

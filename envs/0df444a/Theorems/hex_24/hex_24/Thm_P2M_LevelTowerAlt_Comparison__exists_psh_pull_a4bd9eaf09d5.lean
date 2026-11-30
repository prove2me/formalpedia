-- Prove2me | Theorems.hex_24.hex_24.Thm_P2M_LevelTowerAlt_Comparison__exists_psh_pull_a4bd9eaf09d5
-- name    : P2M_LevelTowerAlt_Comparison__exists_psh_pull_a4bd9eaf09d5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:55.958109+00:00
-- url     : https://prove2.me/theorems/2424d24f-64b4-54d9-b60f-4651af3d3eb1
-- title:
--   P2 M Level Tower Alt Comparison  exists psh pull a4bd9eaf09d5: P2 M Level Tower Alt Comparison  exists psh pull a4bd9eaf09d5
-- statement:
--   The P2 M Level Tower Alt Comparison  exists psh pull a4bd9eaf09d5 construction uses the P2 M Level Tower Alt Comparison  exists psh pull a4bd9eaf09d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L126-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L126-L146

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
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem P2M_LevelTowerAlt_Comparison__exists_psh_pull_a4bd9eaf09d5 [CompactSpace X] [T2Space X] {h : X → Z} (hh : HoloMap A A' h) {Θ : LocPot X} (hΘ : IsPotential A Θ)
    (hΘp : IsPosPot A Θ) {Θ' : LocPot Z} (hΘ' : IsPotential A' Θ') :
    ∃ C : ℝ, ∀ (P : LocPot X) (Q : LocPot Z), IsPotential A P → IsPotential A' Q → IsPsh A' (Q + Θ') →
      (∀ x, LocRe A (fun y => P.φ x y - Q.φ (h x) (h y)) x) → IsPsh A (P + Θ.rsmul C) := by sorry

alias «LevelTowerAlt».«Comparison₂».«exists_psh_pull» := P2M_LevelTowerAlt_Comparison__exists_psh_pull_a4bd9eaf09d5

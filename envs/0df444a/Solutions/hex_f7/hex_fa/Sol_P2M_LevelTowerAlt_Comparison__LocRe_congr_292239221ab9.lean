-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__LocRe_congr_292239221ab9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:24.795729+00:00
-- url     : https://prove2.me/submissions/27eb462f-371b-4139-9e16-2ec87755b471

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Theorems.hex_a2.hex_55.Thm_P2M_LevelTowerAlt_Comparison__holo_mono_dc33cf43fdf5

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
namespace LevelTowerAlt.Comparison₂
namespace LocRe
theorem _root_.solution {u u' : X → ℝ} {x : X} (h : LocRe A u x) (hu : ∀ᶠ y in 𝓝 x, u' y = u y) : LocRe A u' x := by
  obtain ⟨V, hV, hx, G, hG, h⟩ := h
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hu
  exact ⟨V ∩ W, hV.inter hWo, ⟨hx, hxW⟩, G, holo_mono hG Set.inter_subset_left, fun y hy => (hW y hy.2).trans (h y hy.1)⟩
end LocRe
end LevelTowerAlt.Comparison₂

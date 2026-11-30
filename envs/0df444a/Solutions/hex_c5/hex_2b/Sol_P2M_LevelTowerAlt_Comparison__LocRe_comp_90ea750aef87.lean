-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__LocRe_comp_90ea750aef87
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:32:14.84448+00:00
-- url     : https://prove2.me/submissions/a4364a10-4e60-4824-98a0-0880ed4492e0

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Theorems.hex_c3.hex_15.Thm_P2M_LevelTowerAlt_Comparison__holo_comp_337e2316ab0d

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
theorem _root_.solution {u : Z → ℝ} {h : X → Z} (hh : HoloMap A A' h) {x : X} (hu : LocRe A' u (h x)) : LocRe A (fun y => u (h y)) x := by
  obtain ⟨V, hV, hx, G, hG, hu⟩ := hu
  exact ⟨h ⁻¹' V, hV.preimage hh.1, hx, _, holo_comp hG hh, fun y hy => hu _ hy⟩
end LocRe
end LevelTowerAlt.Comparison₂

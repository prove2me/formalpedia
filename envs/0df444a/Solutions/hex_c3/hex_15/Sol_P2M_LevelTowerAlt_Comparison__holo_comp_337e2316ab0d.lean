-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__holo_comp_337e2316ab0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:21:19.3146+00:00
-- url     : https://prove2.me/submissions/3091f4e7-ed3e-49f0-a940-9fd02506bb60

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
variable {e e' : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {A : FinHolAtlas e X} {A' : FinHolAtlas e' Z}
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution {U : Set Z} {g : Z → ℂ} (hg : A'.HoloOn U g) {h : X → Z} (hh : HoloMap A A' h) :
    A.HoloOn (h ⁻¹' U) (g ∘ h) := by
  intro j y hy
  obtain ⟨k, hk⟩ := A'.cover (h ((A.chart j).symm y))
  have h1 := hh.2 j k y ⟨hy.1, hk⟩
  have h2 := hg k (A'.chart k (h ((A.chart j).symm y)))
    ⟨(A'.chart k).map_source hk, by rw [Set.mem_preimage, (A'.chart k).left_inv hk]; exact hy.2⟩
  refine (AnalyticAt.comp (f := A'.chart k ∘ h ∘ (A.chart j).symm) h2 h1).congr ?_
  have hc : ContinuousAt (h ∘ (A.chart j).symm) y := hh.1.continuousAt.comp ((A.chart j).continuousAt_symm hy.1)
  filter_upwards [hc.eventually_mem ((A'.chart k).open_source.mem_nhds hk)] with y' hy'
  have : (A'.chart k).symm (A'.chart k (h ((A.chart j).symm y'))) = h ((A.chart j).symm y') := (A'.chart k).left_inv hy'
  simp [this]
end LevelTowerAlt.Comparison₂

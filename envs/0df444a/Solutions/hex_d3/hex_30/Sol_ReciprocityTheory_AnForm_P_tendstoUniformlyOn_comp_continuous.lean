-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.tendstoUniformlyOn_comp_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:31:04.049189+00:00
-- url     : https://prove2.me/submissions/a4a1221c-8c44-46ee-b17d-90102d57dbe3

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {α ι Z W : Type*} [PseudoMetricSpace Z] [ProperSpace Z]
    [PseudoMetricSpace W] {l : Filter ι} {K : Set α} (G : Z → W) (hG : Continuous G)
    (F : ι → α → Z) (f : α → Z) (hb : Bornology.IsBounded (f '' K))
    (h : TendstoUniformlyOn F f l K) :
    TendstoUniformlyOn (fun t y => G (F t y)) (fun y => G (f y)) l K := by
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z0⟩⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε _
    exact Filter.Eventually.of_forall fun t y _ => (IsEmpty.false (f y)).elim
  obtain ⟨R, hR⟩ := hb.subset_closedBall z0
  have huc := (isCompact_closedBall z0 (R + 1)).uniformContinuousOn_of_continuous hG.continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  filter_upwards [h (min δ 1) (lt_min hδ one_pos)] with t ht y hy
  have h1 := ht y hy
  have hfy : f y ∈ Metric.closedBall z0 R := hR ⟨y, hy, rfl⟩
  have hfy' : f y ∈ Metric.closedBall z0 (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) hfy
  have hFy : F t y ∈ Metric.closedBall z0 (R + 1) := by
    rw [Metric.mem_closedBall] at hfy ⊢
    have h3 := dist_triangle (F t y) (f y) z0
    have h2 : dist (F t y) (f y) < 1 := by
      rw [dist_comm]; exact lt_of_lt_of_le h1 (min_le_right _ _)
    linarith
  exact hδG _ hfy' _ hFy (lt_of_lt_of_le h1 (min_le_left _ _))
end ReciprocityTheory.AnForm.P

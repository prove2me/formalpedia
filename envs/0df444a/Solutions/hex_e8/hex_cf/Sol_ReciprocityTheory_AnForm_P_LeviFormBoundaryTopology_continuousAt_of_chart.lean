-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:56:08.730249+00:00
-- url     : https://prove2.me/submissions/716fa22c-96d5-4252-a26e-623f88fd80e9

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] {E : Type*}
    [TopologicalSpace E] (A : FinHolAtlas e X) (f : X → E) (y : X) (j : Fin A.n)
    (hy : y ∈ (A.chart j).source) (hf : ContinuousAt (f ∘ (A.chart j).symm) (A.chart j y)) :
    ContinuousAt f y := by
  have h1 := ContinuousAt.comp (x := y) hf ((A.chart j).continuousAt hy)
  refine h1.congr ?_
  filter_upwards [(A.chart j).open_source.mem_nhds hy] with z hz
  simp [Function.comp, (A.chart j).left_inv hz]
end ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology

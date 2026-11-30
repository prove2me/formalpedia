-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_image_trans_bbefdefbe819
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:21:50.032096+00:00
-- url     : https://prove2.me/submissions/99b3afa8-9e11-4e6a-bf43-bd51c31cdec7

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
theorem _root_.solution (A : FinHolAtlas e X) (j i : Fin A.n) :
    trans A j i '' overlap A j i = overlap A i j := by
  ext w
  constructor
  · rintro ⟨y, ⟨hy, hyi⟩, rfl⟩
    refine ⟨(A.chart i).map_source hyi, ?_⟩
    show (A.chart i).symm (A.chart i ((A.chart j).symm y)) ∈ (A.chart j).source
    rw [(A.chart i).left_inv hyi]
    exact (A.chart j).map_target hy
  · rintro ⟨hw, hwj⟩
    refine ⟨A.chart j ((A.chart i).symm w), ⟨(A.chart j).map_source hwj, ?_⟩, ?_⟩
    · show (A.chart j).symm (A.chart j ((A.chart i).symm w)) ∈ (A.chart i).source
      rw [(A.chart j).left_inv hwj]
      exact (A.chart i).map_target hw
    · show A.chart i ((A.chart j).symm (A.chart j ((A.chart i).symm w))) = w
      rw [(A.chart j).left_inv hwj, (A.chart i).right_inv hw]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume

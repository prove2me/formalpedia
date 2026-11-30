-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_dens_pos_6d8816055661
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:36:16.88701+00:00
-- url     : https://prove2.me/submissions/ab2c1990-bb42-4b68-8271-3c5944032545

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_70.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_pieceDens_nonneg_a9d754c3ac00
import Theorems.hex_14.hex_17.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_pieceDens_pos_8ed22d5a6611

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
theorem _root_.solution (A : FinHolAtlas e X) (ψ : ChartPartition A) (j : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target) : 0 < dens A ψ j y := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < ψ.χ i ((A.chart j).symm y) := by
    by_contra h
    push Not at h
    have h1 := ψ.sum_eq_one ((A.chart j).symm y)
    have h2 : ∑ i, ψ.χ i ((A.chart j).symm y) ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  exact (pieceDens_pos A ψ j i hy hi).trans_le
    (Finset.single_le_sum (fun k _ => pieceDens_nonneg A ψ j k y) (Finset.mem_univ i))
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume

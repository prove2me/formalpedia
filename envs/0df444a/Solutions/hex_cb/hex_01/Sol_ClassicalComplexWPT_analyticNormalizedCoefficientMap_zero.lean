-- Prove2me | solution 1 for ClassicalComplexWPT.analyticNormalizedCoefficientMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:08:42.515996+00:00
-- url     : https://prove2.me/submissions/96945bde-9f2d-40a5-842e-d00e8eef6b6b

import Definitions.hex_ab.hex_16.Def_ClassicalComplexWPT_AnalyticSeries
import Definitions.hex_07.hex_51.Def_ClassicalComplexWPT_ExactOrder
import Definitions.hex_83.hex_80.Def_ClassicalComplexWPT_WeightedSeries
import Definitions.hex_fd.hex_3e.Def_ClassicalComplexWPT_WeightedCoefficientMap
import Definitions.hex_ea.hex_47.Def_ClassicalComplexWPT_NormalizedCoefficients
import Theorems.hex_06.hex_5f.Thm_ClassicalComplexWPT_originWeightedCoeffs_apply
import Theorems.hex_1f.hex_3b.Thm_ClassicalComplexWPT_normalizedOriginCoeffs_apply
import Theorems.hex_83.hex_45.Thm_ClassicalComplexWPT_ambient_zero_eq
import Theorems.hex_9e.hex_bb.Thm_ClassicalComplexWPT_lastAxis_apply
import Theorems.hex_46.hex_fb.Thm_ClassicalComplexWPT_lastSlice_zero
import Theorems.hex_6e.hex_c5.Thm_ClassicalComplexWPT_monomial_zero
import Theorems.hex_b5.hex_0e.Thm_ClassicalComplexWPT_radius_weightedCoefficientSeries_pos
import Theorems.hex_87.hex_0a.Thm_ClassicalComplexWPT_weightedCoefficientSeries_sum_apply_lastTaylorCoefficient
import Theorems.hex_92.hex_65.Thm_ClassicalComplexWPT_weightedLastCoeffs_apply
attribute [local simp] ClassicalComplexWPT.lastAxis_apply
attribute [local simp] ClassicalComplexWPT.lastSlice_zero
attribute [local simp] ClassicalComplexWPT.monomial_zero
attribute [local simp] ClassicalComplexWPT.weightedLastCoeffs_apply


attribute [local simp] ClassicalComplexWPT.originWeightedCoeffs_apply
attribute [local simp] ClassicalComplexWPT.normalizedOriginCoeffs_apply

set_option autoImplicit true
open Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
open ClassicalComplexWPT
namespace ClassicalComplexWPT
theorem _root_.solution {n : ℕ}
    (p : FormalMultilinearSeries ℂ (Ambient n) ℂ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) :
    analyticNormalizedCoefficientMap p r hr d 0 = normalizedOriginCoeffs p r hr d := by
  have hzq : (0 : Base n) ∈
      Metric.eball (0 : Base n) (weightedCoefficientSeries p r).radius := by
    simpa only [Metric.mem_eball, edist_self] using
      radius_weightedCoefficientSeries_pos p r hr
  have hzp : ((0 : Base n), (0 : ℂ)) ∈
      Metric.eball (0 : Ambient n) p.radius := by
    rw [← ambient_zero_eq n]
    have hp0 : (0 : ℝ≥0∞) < p.radius :=
      (show (0 : ℝ≥0∞) ≤ r by simp).trans_lt hr
    simpa only [Metric.mem_eball, edist_self] using hp0
  have hC0 : (weightedCoefficientSeries p r).sum (0 : Base n) =
      originWeightedCoeffs p r hr := by
    apply lp.ext
    funext k
    exact weightedCoefficientSeries_sum_apply_lastTaylorCoefficient
      p r 0 k hr hzq hzp
  unfold analyticNormalizedCoefficientMap normalizedCoefficientMap normalizedOriginCoeffs
  rw [hC0]
end ClassicalComplexWPT

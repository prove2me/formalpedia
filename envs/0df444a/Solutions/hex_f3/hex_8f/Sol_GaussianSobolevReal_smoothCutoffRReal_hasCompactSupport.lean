-- Prove2me | solution 1 for GaussianSobolevReal.smoothCutoffRReal_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:04.604103+00:00
-- url     : https://prove2.me/submissions/ebddef76-5304-4d79-8a24-17893a6a4ebb

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_b9.hex_3d.Thm_GaussianSobolevReal_smoothCutoffRReal_eq_zero_of_abs_ge

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (smoothCutoffRReal R) := by
  rw [hasCompactSupport_def]
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -2*R) (b := 2*R)) isClosed_closure
  calc closure (Function.support (smoothCutoffRReal R))
      ⊆ closure (Set.Icc (-2*R) (2*R)) := by
        apply closure_mono
        intro x hx
        simp only [Function.mem_support, ne_eq] at hx
        simp only [Set.mem_Icc]
        constructor
        · by_contra hlt
          push Not at hlt
          have habs : 2 * R ≤ |x| := by rw [abs_of_neg (by linarith : x < 0)]; linarith
          exact hx (smoothCutoffRReal_eq_zero_of_abs_ge hR habs)
        · by_contra hgt
          push Not at hgt
          have habs : 2 * R ≤ |x| := by rw [abs_of_nonneg (by linarith : 0 ≤ x)]; linarith
          exact hx (smoothCutoffRReal_eq_zero_of_abs_ge hR habs)
    _ = Set.Icc (-2*R) (2*R) := IsClosed.closure_eq isClosed_Icc
end GaussianSobolevReal

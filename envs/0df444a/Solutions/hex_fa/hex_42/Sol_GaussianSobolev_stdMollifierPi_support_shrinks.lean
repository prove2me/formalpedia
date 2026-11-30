-- Prove2me | solution 1 for GaussianSobolev.stdMollifierPi_support_shrinks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:12.318665+00:00
-- url     : https://prove2.me/submissions/2edad5f2-8cb7-4d48-9cba-bff1d36c9cb3

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_70.hex_80.Thm_GaussianSobolev_stdMollifierPi_tsupport_subset


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Function.support (stdMollifierPi n ε) ⊆ Metric.closedBall (0 : E n) (ε * Real.sqrt n) :=
  subset_trans subset_closure (stdMollifierPi_tsupport_subset hε)
end GaussianSobolev

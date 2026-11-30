-- Prove2me | solution 1 for GaussianSobolev.mollify_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:06.185055+00:00
-- url     : https://prove2.me/submissions/af2d41bb-a108-4499-9523-7a6ee395ce17

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_98.hex_c0.Thm_GaussianSobolev_mollify_eq_convolution
import Theorems.hex_70.hex_80.Thm_GaussianSobolev_stdMollifierPi_tsupport_subset


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {g : E n → ℝ} {R : ℝ} (_hR : 0 < R)
    (hg : tsupport g ⊆ Metric.closedBall (0 : E n) (2 * R))
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollify ε g) ⊆ Metric.closedBall (0 : E n) (2 * R + ε * Real.sqrt n) := by
  rw [mollify_eq_convolution g]
  apply subset_trans (closure_mono (support_convolution_subset mulLR))
  have h1 : Function.support g + Function.support (stdMollifierPi n ε) ⊆
      tsupport g + tsupport (stdMollifierPi n ε) :=
    Set.add_subset_add subset_closure subset_closure
  apply subset_trans (closure_mono h1)
  have h_mol : tsupport (stdMollifierPi n ε) ⊆ Metric.closedBall (0 : E n) (ε * Real.sqrt n) :=
    stdMollifierPi_tsupport_subset hε
  apply subset_trans (closure_mono (Set.add_subset_add hg h_mol))
  have h_add : Metric.closedBall (0 : E n) (2 * R) + Metric.closedBall 0 (ε * Real.sqrt n) =
      Metric.closedBall 0 (2 * R + ε * Real.sqrt n) := by
    rw [closedBall_add_closedBall (by linarith : 0 ≤ 2 * R) (by positivity : 0 ≤ ε * Real.sqrt n)]
    simp
  rw [h_add, IsClosed.closure_eq Metric.isClosed_closedBall]
end GaussianSobolev

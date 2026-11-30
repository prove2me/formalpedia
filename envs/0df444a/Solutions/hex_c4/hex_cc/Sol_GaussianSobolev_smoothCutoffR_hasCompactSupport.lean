-- Prove2me | solution 1 for GaussianSobolev.smoothCutoffR_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:16.019701+00:00
-- url     : https://prove2.me/submissions/14a8ef40-cc41-4954-a6e0-ccf89063daf7

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Theorems.hex_7c.hex_58.Thm_GaussianSobolev_smoothCutoffR_support_subset

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (smoothCutoffR R : E n → ℝ) := by
  rw [hasCompactSupport_def]
  apply IsCompact.of_isClosed_subset (isCompact_closedBall 0 (2 * R)) isClosed_closure
  calc closure (Function.support (smoothCutoffR R))
      ⊆ closure (Metric.closedBall 0 (2 * R)) := closure_mono (smoothCutoffR_support_subset hR)
    _ = Metric.closedBall 0 (2 * R) := IsClosed.closure_eq Metric.isClosed_closedBall
end GaussianSobolev

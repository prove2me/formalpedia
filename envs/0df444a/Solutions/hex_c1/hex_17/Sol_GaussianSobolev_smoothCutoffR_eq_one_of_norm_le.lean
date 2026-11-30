-- Prove2me | solution 1 for GaussianSobolev.smoothCutoffR_eq_one_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:18:55.789891+00:00
-- url     : https://prove2.me/submissions/72cd024f-eb8c-4543-b5aa-684a47fe5991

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
import Theorems.hex_54.hex_af.Thm_GaussianSobolev_smoothCutoff_eq_one_of_le

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {R : ℝ} (hR : 0 < R) {x : E n}
    (hx : ‖x‖ ≤ R) : smoothCutoffR R x = 1 := by
  unfold smoothCutoffR
  apply smoothCutoff_eq_one_of_le
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le)]
  exact div_le_one_of_le₀ hx hR.le
end GaussianSobolev

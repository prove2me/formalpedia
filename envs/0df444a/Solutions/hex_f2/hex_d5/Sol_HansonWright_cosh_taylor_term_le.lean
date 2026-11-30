-- Prove2me | solution 1 for HansonWright.cosh_taylor_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:59:09.761126+00:00
-- url     : https://prove2.me/submissions/a05f60b8-98c9-4c0f-83cc-bee857a34199

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution (y : ℝ) (m : ℕ) :
    y ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤ cosh y := by
  rw [Real.cosh_eq_tsum]
  have hs := (Real.hasSum_cosh y).summable
  have hnonneg : ∀ n : ℕ, 0 ≤ y ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by
    intro n
    exact div_nonneg (Even.pow_nonneg (even_two.mul_right n) y)
      (Nat.cast_nonneg (Nat.factorial (2 * n)))
  have hsingle :=
    hs.sum_le_tsum ({m} : Finset ℕ) (fun n _ => hnonneg n)
  simpa using hsingle
end HansonWright

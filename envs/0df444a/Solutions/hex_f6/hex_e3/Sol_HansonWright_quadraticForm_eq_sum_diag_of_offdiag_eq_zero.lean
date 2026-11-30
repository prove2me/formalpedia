-- Prove2me | solution 1 for HansonWright.quadraticForm_eq_sum_diag_of_offdiag_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:01:09.847524+00:00
-- url     : https://prove2.me/submissions/f4750999-bb2c-4068-b7d6-18737ff4505b

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hA_diag : ∀ i j, i ≠ j → A i j = 0) :
    quadraticForm A x = ∑ i, A i i * x i ^ 2 := by
  unfold quadraticForm
  apply Finset.sum_congr rfl
  intro i _
  calc
    ∑ j, A i j * x i * x j = A i i * x i * x i := by
      exact Finset.sum_eq_single i
        (fun j _ hji => by
          rw [hA_diag i j hji.symm]
          ring)
        (fun hi => (hi (Finset.mem_univ i)).elim)
    _ = A i i * x i ^ 2 := by ring_nf
end HansonWright

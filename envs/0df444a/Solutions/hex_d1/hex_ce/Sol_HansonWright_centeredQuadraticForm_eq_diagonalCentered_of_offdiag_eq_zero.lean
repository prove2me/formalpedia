-- Prove2me | solution 1 for HansonWright.centeredQuadraticForm_eq_diagonalCentered_of_offdiag_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:07.790747+00:00
-- url     : https://prove2.me/submissions/dc463015-4335-42a1-a542-f76c5efc5e2b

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
import Theorems.hex_f6.hex_e3.Thm_HansonWright_quadraticForm_eq_sum_diag_of_offdiag_eq_zero
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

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
theorem _root_.solution
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K : ℝ}
    (hA_diag : ∀ i j, i ≠ j → A i j = 0)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ) :
    centeredQuadraticForm μ A X = diagonalCenteredQuadraticForm μ A X := by
  have hterm_int : ∀ i, Integrable (fun ω => A i i * X i ω ^ 2) μ := by
    intro i
    exact ((integrable_pow_of_integrable_exp_mul
      (X := X i) (t := 1) one_ne_zero
      (by simpa using (hX_subG i).integrable_exp_mul 1)
      (by simpa using (hX_subG i).integrable_exp_mul (-1)) 2).const_mul (A i i))
  ext ω
  unfold centeredQuadraticForm randomQuadraticForm diagonalCenteredQuadraticForm
  have hqfun :
      (fun ω => quadraticForm A fun i => X i ω) =
        (fun ω => ∑ i, A i i * X i ω ^ 2) := by
    ext ω
    exact quadraticForm_eq_sum_diag_of_offdiag_eq_zero hA_diag
  rw [quadraticForm_eq_sum_diag_of_offdiag_eq_zero hA_diag]
  rw [show (∫ ω, quadraticForm A (fun i => X i ω) ∂μ) =
      ∫ ω, (∑ i, A i i * X i ω ^ 2) ∂μ by rw [hqfun]]
  have hintegral :
      ∫ ω, (∑ i, A i i * X i ω ^ 2) ∂μ =
        ∑ i, ∫ ω, A i i * X i ω ^ 2 ∂μ := by
    rw [integral_finsetSum]
    intro i _
    exact hterm_int i
  rw [hintegral]
  calc
    (∑ i, A i i * X i ω ^ 2) - ∑ i, ∫ (ω : Ω), A i i * X i ω ^ 2 ∂μ
        = ∑ i, (A i i * X i ω ^ 2 - ∫ (ω : Ω), A i i * X i ω ^ 2 ∂μ) := by
            rw [← Finset.sum_sub_distrib]
    _ = ∑ i, A i i * (X i ω ^ 2 - ∫ (ω : Ω), X i ω ^ 2 ∂μ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul]
        ring_nf
end HansonWright

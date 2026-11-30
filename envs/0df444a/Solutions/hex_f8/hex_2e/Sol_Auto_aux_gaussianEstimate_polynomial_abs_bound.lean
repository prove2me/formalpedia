-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_polynomial_abs_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:20.831479+00:00
-- url     : https://prove2.me/submissions/3eb91360-f0f8-47a1-93fe-7f09e701d7c3

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_94.hex_6d.Thm_Auto_aux_gaussianEstimate_coeff_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |aux_gaussianEstimate_polynomial n x| ≤
      ∑ l ∈ Finset.range (n / 2 + 1), aux_gaussianEstimate_coeff n l := by
  simp only [aux_gaussianEstimate_polynomial, Finset.sum_apply]
  calc
    |∑ l ∈ Finset.range (n / 2 + 1),
        aux_gaussianEstimate_coeff n l * x ^ (n - 2 * l)| ≤
        ∑ l ∈ Finset.range (n / 2 + 1),
          |aux_gaussianEstimate_coeff n l * x ^ (n - 2 * l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l ∈ Finset.range (n / 2 + 1),
        aux_gaussianEstimate_coeff n l * |x| ^ (n - 2 * l) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [abs_mul, abs_pow, abs_of_nonneg (aux_gaussianEstimate_coeff_nonneg n l)]
    _ ≤ ∑ l ∈ Finset.range (n / 2 + 1), aux_gaussianEstimate_coeff n l * 1 := by
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_left
        (pow_le_one₀ (abs_nonneg x) hx) (aux_gaussianEstimate_coeff_nonneg n l)
    _ = ∑ l ∈ Finset.range (n / 2 + 1), aux_gaussianEstimate_coeff n l := by simp
end Auto

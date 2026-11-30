-- Prove2me | solution 1 for HansonWright.integral_randomQuadraticForm_offDiagonal_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:09.75084+00:00
-- url     : https://prove2.me/submissions/5d7d744d-ba44-436f-ab63-7f45a83090e7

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
import Theorems.hex_1c.hex_e1.Thm_HansonWright_hasSubgaussianMGF_integral_eq_zero
import Theorems.hex_d8.hex_3d.Thm_IsSubGaussian_integrable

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
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Fin n → Ω → ℝ} {K : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ) :
    ∫ ω, randomQuadraticForm (offDiagonalMatrix A) X ω ∂μ = 0 := by
  classical
  have hterm_int : ∀ i j,
      Integrable (fun ω => offDiagonalMatrix A i j * X i ω * X j ω) μ := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [offDiagonalMatrix]
    · have hmul : Integrable ((X i) * (X j)) μ :=
        (h_indep.indepFun hij).integrable_mul (hX_subG i).integrable
          (hX_subG j).integrable
      convert hmul.const_mul (A i j) using 1
      ext ω
      simp [offDiagonalMatrix, hij]
      ring
  have hrow_int : ∀ i,
      Integrable (fun ω => ∑ j, offDiagonalMatrix A i j * X i ω * X j ω) μ := by
    intro i
    exact integrable_finsetSum _ fun j _ => hterm_int i j
  calc
    ∫ ω, randomQuadraticForm (offDiagonalMatrix A) X ω ∂μ
        = ∑ i, ∑ j,
            ∫ ω, offDiagonalMatrix A i j * X i ω * X j ω ∂μ := by
          unfold randomQuadraticForm quadraticForm
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl
            intro i _
            rw [integral_finsetSum]
            intro j _
            exact hterm_int i j
          · intro i _
            exact hrow_int i
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          apply Finset.sum_eq_zero
          intro j _
          by_cases hij : i = j
          · subst j
            simp [offDiagonalMatrix]
          · have hpair := h_indep.indepFun hij
            have hmeas_i : AEStronglyMeasurable (X i) μ :=
              (hX_subG i).integrable.aestronglyMeasurable
            have hmeas_j : AEStronglyMeasurable (X j) μ :=
              (hX_subG j).integrable.aestronglyMeasurable
            have hmul_eq :
                ∫ ω, X i ω * X j ω ∂μ =
                  (∫ ω, X i ω ∂μ) * (∫ ω, X j ω ∂μ) :=
              hpair.integral_fun_mul_eq_mul_integral hmeas_i hmeas_j
            calc
              ∫ ω, offDiagonalMatrix A i j * X i ω * X j ω ∂μ
                  = ∫ ω, A i j * (X i ω * X j ω) ∂μ := by
                    apply integral_congr_ae
                    filter_upwards with ω
                    simp [offDiagonalMatrix, hij]
                    ring
              _ = A i j * ∫ ω, X i ω * X j ω ∂μ := by
                    rw [integral_const_mul]
              _ = A i j * ((∫ ω, X i ω ∂μ) * (∫ ω, X j ω ∂μ)) := by
                    rw [hmul_eq]
              _ = 0 := by
                    rw [hasSubgaussianMGF_integral_eq_zero (hX_subG i)]
                    ring
end HansonWright

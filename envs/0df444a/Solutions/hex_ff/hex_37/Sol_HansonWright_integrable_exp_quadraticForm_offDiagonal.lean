-- Prove2me | solution 1 for HansonWright.integrable_exp_quadraticForm_offDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:52.703087+00:00
-- url     : https://prove2.me/submissions/09a9e70e-5762-477f-ba7e-83eaf2d5f9d4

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
import Theorems.hex_08.hex_f4.Thm_HansonWright_operatorNorm_nonneg
import Theorems.hex_80.hex_a3.Thm_HansonWright_operatorNorm_cutMatrix_le
import Theorems.hex_dc.hex_96.Thm_HansonWright_exp_mul_quadraticForm_offDiagonal_le_average_cut
import Theorems.hex_19.hex_dd.Thm_HansonWright_randomQuadraticForm_aemeasurable
import Theorems.hex_f0.hex_02.Thm_HansonWright_integrable_exp_quadraticForm_cutMatrix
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
    {X : Fin n → Ω → ℝ} {K l : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsmall :
      (K ^ 2 * (4 * l) ^ 2 / 2) * K ^ 2 * operatorNorm A ^ 2 * exp 1 < 1) :
    Integrable
      (fun ω => exp (l * quadraticForm (offDiagonalMatrix A) (fun i => X i ω))) μ := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  let R : Ω → ℝ := fun ω =>
    (P.card : ℝ)⁻¹ *
      ∑ s ∈ P, exp (4 * l * quadraticForm (cutMatrix A s) (fun i => X i ω))
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i => (hX_subG i).aemeasurable
  have hsmall_cut : ∀ s ∈ P,
      (K ^ 2 * (4 * l) ^ 2 / 2) * K ^ 2 *
          operatorNorm (cutMatrix A s) ^ 2 * exp 1 < 1 := by
    intro s hs
    have hop_sq : operatorNorm (cutMatrix A s) ^ 2 ≤ operatorNorm A ^ 2 := by
      nlinarith [operatorNorm_cutMatrix_le A s, operatorNorm_nonneg (cutMatrix A s),
        operatorNorm_nonneg A]
    have hcoef_nonneg :
        0 ≤ (K ^ 2 * (4 * l) ^ 2 / 2) * K ^ 2 * exp 1 := by positivity
    calc
      (K ^ 2 * (4 * l) ^ 2 / 2) * K ^ 2 *
          operatorNorm (cutMatrix A s) ^ 2 * exp 1
          = ((K ^ 2 * (4 * l) ^ 2 / 2) * K ^ 2 * exp 1) *
              operatorNorm (cutMatrix A s) ^ 2 := by ring
      _ ≤ ((K ^ 2 * (4 * l) ^ 2 / 2) * K ^ 2 * exp 1) *
            operatorNorm A ^ 2 :=
          mul_le_mul_of_nonneg_left hop_sq hcoef_nonneg
      _ = (K ^ 2 * (4 * l) ^ 2 / 2) * K ^ 2 * operatorNorm A ^ 2 * exp 1 := by
          ring
      _ < 1 := hsmall
  have hR_int : Integrable R μ := by
    dsimp [R]
    refine (integrable_finsetSum P fun s hs => ?_).const_mul _
    exact integrable_exp_quadraticForm_cutMatrix A s h_indep hX_subG (hsmall_cut s hs)
  have hleft_aesm :
      AEStronglyMeasurable
        (fun ω => exp (l * quadraticForm (offDiagonalMatrix A) (fun i => X i ω))) μ := by
    have hleft_ae :
        AEMeasurable
          (fun ω => exp (l * quadraticForm (offDiagonalMatrix A) (fun i => X i ω))) μ :=
      ((randomQuadraticForm_aemeasurable (offDiagonalMatrix A) hX_meas).const_mul l).exp
    exact hleft_ae.aestronglyMeasurable
  have hpoint :
      (fun ω => exp (l * quadraticForm (offDiagonalMatrix A) (fun i => X i ω)))
        ≤ᵐ[μ] R := by
    filter_upwards with ω
    simpa [R, P] using
      exp_mul_quadraticForm_offDiagonal_le_average_cut A (fun i => X i ω) l
  refine Integrable.mono' hR_int hleft_aesm ?_
  filter_upwards [hpoint] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _)]
  exact hω
end HansonWright

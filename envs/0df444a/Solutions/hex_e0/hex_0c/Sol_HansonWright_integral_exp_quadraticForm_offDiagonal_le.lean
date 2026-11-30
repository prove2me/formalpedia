-- Prove2me | solution 1 for HansonWright.integral_exp_quadraticForm_offDiagonal_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:08.541631+00:00
-- url     : https://prove2.me/submissions/1bedcb67-1ce0-470a-9372-4821d3bff1a0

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
import Theorems.hex_e5.hex_66.Thm_HansonWright_frobeniusNorm_cutMatrix_sq_le
import Theorems.hex_dc.hex_96.Thm_HansonWright_exp_mul_quadraticForm_offDiagonal_le_average_cut
import Theorems.hex_f0.hex_02.Thm_HansonWright_integrable_exp_quadraticForm_cutMatrix
import Theorems.hex_91.hex_f6.Thm_HansonWright_integral_exp_quadraticForm_cutMatrix_le
import Theorems.hex_ff.hex_37.Thm_HansonWright_integrable_exp_quadraticForm_offDiagonal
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
      (K ^ 2 * (4 * l) ^ 2 / 2) * K ^ 2 * operatorNorm A ^ 2 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (l * quadraticForm (offDiagonalMatrix A) (fun i => X i ω)) ∂μ ≤
      exp (exp 1 ^ 2 * (4 * l) ^ 2 * K ^ 4 * frobeniusNorm A ^ 2) := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  let R : Ω → ℝ := fun ω =>
    (P.card : ℝ)⁻¹ *
      ∑ s ∈ P, exp (4 * l * quadraticForm (cutMatrix A s) (fun i => X i ω))
  let B : ℝ := exp (exp 1 ^ 2 * (4 * l) ^ 2 * K ^ 4 * frobeniusNorm A ^ 2)
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i => (hX_subG i).aemeasurable
  have hP_pos : 0 < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩
  have hsmall_cut : ∀ s ∈ P,
      (K ^ 2 * (4 * l) ^ 2 / 2) * K ^ 2 *
          operatorNorm (cutMatrix A s) ^ 2 * exp 1 ≤ 1 / 2 := by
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
      _ ≤ 1 / 2 := hsmall
  have hcut_int : ∀ s ∈ P,
      Integrable (fun ω =>
        exp (4 * l * quadraticForm (cutMatrix A s) (fun i => X i ω))) μ := by
    intro s hs
    exact integrable_exp_quadraticForm_cutMatrix A s h_indep hX_subG
      (lt_of_le_of_lt (hsmall_cut s hs) (by norm_num))
  have hR_int : Integrable R μ := by
    dsimp [R]
    exact (integrable_finsetSum P hcut_int).const_mul _
  have hleft_int :
      Integrable
        (fun ω => exp (l * quadraticForm (offDiagonalMatrix A) (fun i => X i ω))) μ :=
    integrable_exp_quadraticForm_offDiagonal A h_indep hX_subG
      (lt_of_le_of_lt hsmall (by norm_num))
  have hpoint :
      (fun ω => exp (l * quadraticForm (offDiagonalMatrix A) (fun i => X i ω)))
        ≤ᵐ[μ] R := by
    filter_upwards with ω
    simpa [R, P] using
      exp_mul_quadraticForm_offDiagonal_le_average_cut A (fun i => X i ω) l
  have hcut_bound : ∀ s ∈ P,
      ∫ ω, exp (4 * l * quadraticForm (cutMatrix A s) (fun i => X i ω)) ∂μ ≤ B := by
    intro s hs
    have hbase :=
      integral_exp_quadraticForm_cutMatrix_le A s h_indep hX_subG (hsmall_cut s hs)
    have hfrob := frobeniusNorm_cutMatrix_sq_le A s
    have hcoef_nonneg : 0 ≤ exp 1 ^ 2 * (4 * l) ^ 2 * K ^ 4 := by positivity
    have hexp_le :
        exp (exp 1 ^ 2 * (4 * l) ^ 2 * K ^ 4 *
            frobeniusNorm (cutMatrix A s) ^ 2) ≤ B := by
      dsimp [B]
      apply exp_le_exp.mpr
      calc
        exp 1 ^ 2 * (4 * l) ^ 2 * K ^ 4 * frobeniusNorm (cutMatrix A s) ^ 2
            = (exp 1 ^ 2 * (4 * l) ^ 2 * K ^ 4) *
                frobeniusNorm (cutMatrix A s) ^ 2 := by ring
        _ ≤ (exp 1 ^ 2 * (4 * l) ^ 2 * K ^ 4) * frobeniusNorm A ^ 2 :=
            mul_le_mul_of_nonneg_left hfrob hcoef_nonneg
        _ = exp 1 ^ 2 * (4 * l) ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by ring
    exact hbase.trans hexp_le
  calc
    ∫ ω, exp (l * quadraticForm (offDiagonalMatrix A) (fun i => X i ω)) ∂μ
        ≤ ∫ ω, R ω ∂μ := integral_mono_ae hleft_int hR_int hpoint
    _ = (P.card : ℝ)⁻¹ *
          ∑ s ∈ P, ∫ ω,
            exp (4 * l * quadraticForm (cutMatrix A s) (fun i => X i ω)) ∂μ := by
          dsimp [R]
          rw [integral_const_mul]
          congr 1
          rw [integral_finsetSum]
          intro s hs
          exact hcut_int s hs
    _ ≤ (P.card : ℝ)⁻¹ * ∑ s ∈ P, B := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun s hs => hcut_bound s hs) (inv_nonneg.mpr hP_pos.le)
    _ = B := by
          simp
          field_simp [ne_of_gt hP_pos]
end HansonWright

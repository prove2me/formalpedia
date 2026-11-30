-- Prove2me | solution 1 for HansonWright.integral_exp_mul_snd_fst_prod_le_of_hasSubgaussianMGF_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:15.40959+00:00
-- url     : https://prove2.me/submissions/61237f01-51e2-4d58-9389-88e18ce9b272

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
import Theorems.hex_37.hex_b0.Thm_HansonWright_integral_exp_mul_sq_le_exp_linear_of_hasSubgaussianMGF_of_le
import Theorems.hex_21.hex_5c.Thm_HansonWright_integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le
import Theorems.hex_d1.hex_62.Thm_HansonWright_integrable_exp_mul_snd_fst_prod_of_hasSubgaussianMGF_of_le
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
    {νX νY : Measure ℝ} [IsProbabilityMeasure νX] [IsProbabilityMeasure νY]
    {cX cY : ℝ≥0} (hX : HasSubgaussianMGF id cX νX)
    (hY : HasSubgaussianMGF id cY νY) {C0 θ : ℝ}
    (hC0 : 0 < C0) (hcX : (cX : ℝ) ≤ C0) (hcY : (cY : ℝ) ≤ C0)
    (hθ_half : (C0 * θ ^ 2 / 2) * C0 * exp 1 ≤ 1 / 2) :
    ∫ p : ℝ × ℝ, exp (θ * p.2 * p.1) ∂(νY.prod νX) ≤
      exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) := by
  let f : ℝ × ℝ → ℝ := fun p => exp (θ * p.2 * p.1)
  have hf_int :
      Integrable f (νY.prod νX) :=
    integrable_exp_mul_snd_fst_prod_of_hasSubgaussianMGF_of_le
      hX hY hC0 hcX hcY hθ_half
  have hθ2_nonneg : 0 ≤ C0 * θ ^ 2 / 2 := by positivity
  have hbound_int :
      Integrable (fun y : ℝ => exp ((C0 * θ ^ 2 / 2) * y ^ 2)) νY :=
    integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le hY hθ2_nonneg hC0 hcY (by
      linarith [hθ_half])
  have houter_bound :
      (fun y : ℝ => ∫ x, f (y, x) ∂νX) ≤ᵐ[νY]
        fun y : ℝ => exp ((C0 * θ ^ 2 / 2) * y ^ 2) := by
    filter_upwards with y
    have hinner_eq :
        ∫ x, f (y, x) ∂νX = mgf id νX (θ * y) := by
      unfold mgf
      apply integral_congr_ae
      filter_upwards with x
      dsimp [f]
      ring_nf
    have hmgf := hX.mgf_le (θ * y)
    have hquad_le :
        (cX : ℝ) * (θ * y) ^ 2 / 2 ≤ C0 * θ ^ 2 * y ^ 2 / 2 := by
      have hnonneg : 0 ≤ (θ * y) ^ 2 / 2 := by positivity
      calc
        (cX : ℝ) * (θ * y) ^ 2 / 2 =
            (cX : ℝ) * ((θ * y) ^ 2 / 2) := by ring_nf
        _ ≤ C0 * ((θ * y) ^ 2 / 2) := mul_le_mul_of_nonneg_right hcX hnonneg
        _ = C0 * θ ^ 2 * y ^ 2 / 2 := by ring_nf
    rw [hinner_eq]
    calc
      mgf id νX (θ * y) ≤ exp ((cX : ℝ) * (θ * y) ^ 2 / 2) := hmgf
      _ ≤ exp (C0 * θ ^ 2 * y ^ 2 / 2) := exp_le_exp.mpr hquad_le
      _ = exp ((C0 * θ ^ 2 / 2) * y ^ 2) := by ring_nf
  calc
    ∫ p : ℝ × ℝ, exp (θ * p.2 * p.1) ∂(νY.prod νX)
        = ∫ y, ∫ x, f (y, x) ∂νX ∂νY := by
          rw [integral_prod f hf_int]
    _ ≤ ∫ y, exp ((C0 * θ ^ 2 / 2) * y ^ 2) ∂νY := by
          exact integral_mono_ae hf_int.integral_prod_left hbound_int houter_bound
    _ ≤ exp (2 * exp 1 * ((C0 * θ ^ 2 / 2) * C0 * exp 1)) :=
          integral_exp_mul_sq_le_exp_linear_of_hasSubgaussianMGF_of_le
            hY hθ2_nonneg hC0 hcY hθ_half
    _ = exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) := by
          congr 1
          ring_nf
end HansonWright

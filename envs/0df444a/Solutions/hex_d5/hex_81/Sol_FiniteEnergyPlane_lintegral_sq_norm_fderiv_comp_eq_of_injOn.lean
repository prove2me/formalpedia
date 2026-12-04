-- Prove2me | solution 1 for FiniteEnergyPlane.lintegral_sq_norm_fderiv_comp_eq_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T00:41:13.455206+00:00
-- url     : https://prove2.me/submissions/b75ed0a9-500a-4f18-88a6-f13de0a2008e

import Mathlib



/-! LCOMP: the Dirichlet integral `∫ ‖Dv‖²` is invariant under injective holomorphic changes of
variables. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

theorem bpb_det_mul (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det =
      Complex.normSq c := by
  rw [ContinuousLinearMap.det]
  have : (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = ((LinearMap.mulLeft ℂ c : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) := by
    ext x <;> simp [mul_comm]
  rw [this, LinearMap.det_restrictScalars, ← Algebra.norm_complex_apply]
  congr 1
  exact LinearMap.det_mulLeft c

theorem bpb_norm_comp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℂ →L[ℝ] E) (c : ℂ) :
    ‖B.comp ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)‖ = ‖c‖ * ‖B‖ := by
  set M : ℂ → ℂ →L[ℝ] ℂ := fun c => (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ
    with hM
  have hMn : ∀ c, ‖M c‖ ≤ ‖c‖ := fun c => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    simp [hM, norm_smul, mul_comm]
  refine le_antisymm ?_ ?_
  · calc ‖B.comp (M c)‖ ≤ ‖B‖ * ‖M c‖ := B.opNorm_comp_le _
      _ ≤ ‖B‖ * ‖c‖ := mul_le_mul_of_nonneg_left (hMn c) (norm_nonneg _)
      _ = ‖c‖ * ‖B‖ := mul_comm _ _
  · rcases eq_or_ne c 0 with hc | hc
    · simp [hc]
    · have hB : B = (B.comp (M c)).comp (M c⁻¹) := by
        ext x; simp [hM, smul_smul, hc]
      have h1 : ‖B‖ ≤ ‖B.comp (M c)‖ * ‖c⁻¹‖ := by
        conv_lhs => rw [hB]
        exact ((B.comp (M c)).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (hMn _) (norm_nonneg _))
      rw [norm_inv] at h1
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
      calc ‖c‖ * ‖B‖ ≤ ‖c‖ * (‖B.comp (M c)‖ * ‖c‖⁻¹) :=
            mul_le_mul_of_nonneg_left h1 hcpos.le
        _ = ‖B.comp (M c)‖ := by field_simp

theorem lintegral_sq_norm_fderiv_comp_eq_of_injOn_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ℂ → E) (f : ℂ → ℂ) (W : Set ℂ) (hW : MeasurableSet W)
    (hf : ∀ z ∈ W, DifferentiableAt ℂ f z) (hinj : Set.InjOn f W)
    (hv : ∀ z ∈ W, DifferentiableAt ℝ v (f z)) :
    ∫⁻ z in W, ENNReal.ofReal (‖fderiv ℝ (fun z => v (f z)) z‖ ^ 2) =
      ∫⁻ z in f '' W, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) := by
  have hd : ∀ x ∈ W, HasFDerivWithinAt f
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f x)).restrictScalars ℝ) W x := by
    intro x hx
    exact ((hf x hx).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hW hd hinj]
  refine setLIntegral_congr_fun hW (fun x hx => ?_)
  have hch : fderiv ℝ (fun z => v (f z)) x = (fderiv ℝ v (f x)).comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f x)).restrictScalars ℝ) :=
    ((hv x hx).hasFDerivAt.comp x
      ((hf x hx).hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [hch, bpb_norm_comp_mul, bpb_det_mul, abs_of_nonneg (Complex.normSq_nonneg _),
    ← ENNReal.ofReal_mul (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
  congr 1
  ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ℂ → E) (f : ℂ → ℂ) (W : Set ℂ) (hW : MeasurableSet W)
    (hf : ∀ z ∈ W, DifferentiableAt ℂ f z) (hinj : Set.InjOn f W)
    (hv : ∀ z ∈ W, DifferentiableAt ℝ v (f z)) :
    ∫⁻ z in W, ENNReal.ofReal (‖fderiv ℝ (fun z => v (f z)) z‖ ^ 2) =
      ∫⁻ z in f '' W, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) :=
  lintegral_sq_norm_fderiv_comp_eq_of_injOn_aux v f W hW hf hinj hv

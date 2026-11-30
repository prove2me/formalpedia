-- Prove2me | solution 1 for PI.Bochner.exists_measure_of_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:12:21.107619+00:00
-- url     : https://prove2.me/submissions/a71a0f4b-6518-4102-9e53-9d228ae31108

import Mathlib
import Definitions.hex_f1.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_StepGelfand
import Definitions.hex_1f.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_RMKComplex
import Theorems.hex_77.hex_2f.Thm_PI_Bochner_ofR_add
import Theorems.hex_80.hex_c1.Thm_PI_Bochner_ofR_smul
import Theorems.hex_49.hex_4d.Thm_PI_Bochner_eq_ofR_re_add_im
import Theorems.hex_24.hex_2e.Thm_PI_Bochner_nonneg_ofR
import Theorems.hex_f1.hex_21.Thm_PI_Bochner_ofR_eq_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate ComplexOrder CompactlySupported
open PI PI.Bochner
variable {X : Type*} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
namespace PI.Bochner
theorem _root_.solution (Λ : C(X, ℂ) →ₗ[ℂ] ℂ)
    (hΛ : ∀ f : C(X, ℂ), 0 ≤ Λ (star f * f)) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℂ), Λ f = ∫ x, f x ∂μ := by
  let e := CompactlySupportedContinuousMap.continuousMapEquiv (α := X) (β := ℝ)
  let L : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => (Λ (ofR (e.symm f))).re
      map_add' := fun f g => by
        have h1 : e.symm (f + g) = e.symm f + e.symm g := by ext x; simp [e]
        simp only [h1, ofR_add, map_add, Complex.add_re]
      map_smul' := fun c f => by
        have h1 : e.symm (c • f) = c • e.symm f := by ext x; simp [e]
        simp only [h1, ofR_smul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply] }
  let Lp := PositiveLinearMap.mk₀ L (fun f hf => by
    show 0 ≤ (Λ (ofR (e.symm f))).re
    have hfx : ∀ x, 0 ≤ (e.symm f) x := fun x => by
      have h2 : (0 : CompactlySupportedContinuousMap X ℝ) x ≤ f x := hf x
      simpa [e] using h2
    exact (Complex.nonneg_iff.1 (nonneg_ofR Λ hΛ hfx)).1)
  refine ⟨RealRMK.rieszMeasure Lp, inferInstance, fun f => ?_⟩
  have hint : ∀ g : C(X, ℝ), ∫ x, g x ∂(RealRMK.rieszMeasure Lp) = (Λ (ofR g)).re := fun g => by
    have h := RealRMK.integral_rieszMeasure Lp (e g)
    have h3 : e.symm (e g) = g := e.symm_apply_apply g
    simp only [e, CompactlySupportedContinuousMap.continuousMapEquiv_apply_toFun] at h
    rw [h]
    show (Λ (ofR (e.symm (e g)))).re = _
    rw [h3]
  have hI : Integrable (fun x => f x) (RealRMK.rieszMeasure Lp) := by
    first
      | exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      | exact ContinuousMap.integrable f
      | exact (integrableOn_univ).1 (f.continuous.continuousOn.integrableOn_compact isCompact_univ)
  conv_lhs => rw [eq_ofR_re_add_im f]
  rw [map_add, map_smul, ofR_eq_re Λ hΛ, ofR_eq_re Λ hΛ (imC f), ← hint, ← hint, smul_eq_mul,
    ← integral_re_add_im hI]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex]
  rw [mul_comm]
  rfl
end PI.Bochner

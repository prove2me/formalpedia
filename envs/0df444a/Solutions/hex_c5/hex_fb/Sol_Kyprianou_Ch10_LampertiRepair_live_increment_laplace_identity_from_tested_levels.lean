-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.live_increment_laplace_identity_from_tested_levels
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:47:12.042326+00:00
-- url     : https://prove2.me/submissions/ed8b9f27-b5f4-47d2-b5bb-67d908a2f018

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_87.hex_89.Thm_Kyprianou_Ch10_Grey_weighted_integrals_from_set_integrals
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (m₀ : MeasurableSpace Ω) (h₀ : m₀ ≤ m)
    (S R : Set Ω) (hS : @MeasurableSet Ω m₀ S) (hR : @MeasurableSet Ω m R) (hRS : R ⊆ S)
    (X Y : Ω → ℝ) (hX : @Measurable Ω ℝ m₀ _ X) (hY : @Measurable Ω ℝ m _ Y)
    (q ψΔ : ℝ)
    (hE : ∀ B : Set Ω, @MeasurableSet Ω m₀ B →
      (∫⁻ w in B, R.indicator (fun w => ENNReal.ofReal (Real.exp (-q * Y w))) w ∂P) =
      ∫⁻ w in B, S.indicator (fun w => ENNReal.ofReal (Real.exp (ψΔ - q * X w))) w ∂P)
    (A : Set Ω) (hA : @MeasurableSet Ω m₀ A) :
    (∫⁻ w in A ∩ R, ENNReal.ofReal (Real.exp (-q * (Y w-X w))) ∂P) =
      ENNReal.ofReal (Real.exp ψΔ) * P (A ∩ S) := by
  let U := R.indicator (fun w => ENNReal.ofReal (Real.exp (-q * Y w)))
  let V := S.indicator (fun w => ENNReal.ofReal (Real.exp (ψΔ - q * X w)))
  let W := fun w => ENNReal.ofReal (Real.exp (q * X w))
  have hU : @Measurable Ω ℝ≥0∞ m _ U := by
    exact (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (hY.const_mul _))).indicator hR
  have HX : @Measurable Ω ℝ m _ X := hX.mono h₀ le_rfl
  have hV : @Measurable Ω ℝ≥0∞ m _ V := by
    exact (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((HX.const_mul _).const_sub _))).indicator (h₀ _ hS)
  have hW : @Measurable Ω ℝ≥0∞ m₀ _ W := by
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hX.const_mul _))
  have ht := @Kyprianou.Ch10.Grey.weighted_integrals_from_set_integrals Ω m P m₀ h₀ U V W hU hV hW hE A hA
  have eU (w : Ω) : W w * U w = R.indicator
      (fun z => ENNReal.ofReal (Real.exp (-q * (Y z-X z)))) w := by
    by_cases hw : w ∈ R
    · simp [W,U,hw,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      ring
    · simp [W,U,hw]
  have eV (w : Ω) : W w * V w = S.indicator (fun _ => ENNReal.ofReal (Real.exp ψΔ)) w := by
    by_cases hw : w ∈ S
    · simp [W,V,hw,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    · simp [W,V,hw]
  simp_rw [eU,eV] at ht
  rw [lintegral_indicator hR, lintegral_indicator (h₀ _ hS),
      Measure.restrict_restrict hR,Measure.restrict_restrict (h₀ _ hS),
      inter_comm R A,inter_comm S A,lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter] at ht
  exact ht

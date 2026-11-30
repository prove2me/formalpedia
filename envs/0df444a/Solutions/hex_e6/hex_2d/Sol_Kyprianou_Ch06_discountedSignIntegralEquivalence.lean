-- Prove2me | solution 1 for Kyprianou.Ch06.discountedSignIntegralEquivalence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:47:23.492576+00:00
-- url     : https://prove2.me/submissions/438b416a-f4c0-40fb-9a35-5562bf5a8878

import Theorems.hex_1c.hex_d3.Thm_Kyprianou_Ch06_spitzerDiscountedIntegralDivergence
import Theorems.hex_cd.hex_31.Thm_Kyprianou_Ch06_spitzerDivergenceEquivalentToSmallTimeWithFiniteTail
import Theorems.hex_e8.hex_40.Thm_Kyprianou_Ch06_spitzerDiscountedTailFiniteENNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Kyprianou.Ch06
open scoped ENNReal
set_option autoImplicit false

/-- The discounted positive-half-line integral diverges exactly when
the undiscounted small-time integral does. -/
theorem solution (a : Real → ENNReal) (ha : Measurable a)
    (hb : ∀ t, a t≤1) :
    (∫⁻ t in Ioi (0:Real), ENNReal.ofReal (1/t)*
      (ENNReal.ofReal (Real.exp (-t))*a t) ∂volume)=⊤ ↔
    (∫⁻ t in Ioo (0:Real) 1, ENNReal.ofReal (1/t)*a t ∂volume)=⊤ := by
  let f (t : Real) := ENNReal.ofReal (1/t)*a t
  let g (t : Real) := ENNReal.ofReal (Real.exp (-t))*f t
  have hf : Measurable f := (measurable_const.div measurable_id).ennreal_ofReal.mul ha
  have hEq (t : Real) : g t=ENNReal.ofReal (1/t)*(ENNReal.ofReal (Real.exp (-t))*a t) := by
    dsimp [g,f]; ac_rfl
  have hR : Measurable (fun t => (a t).toReal) := ENNReal.measurable_toReal.comp ha
  have hTail0 := spitzerDiscountedTailFiniteENNReal 1 zero_lt_one (fun t => (a t).toReal) hR
    (fun t _ => ⟨ENNReal.toReal_nonneg,by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top (hb t)⟩)
  have hTail : (∫⁻ t in Ioi (1:Real),g t ∂volume)<⊤ := by
    convert hTail0 using 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0<t := zero_lt_one.trans ht
    dsimp [g,f]
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hb t)),
      ← ENNReal.ofReal_mul (by positivity : 0≤(1:Real)/t),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    ring
  have hsmall := spitzerDivergenceEquivalentToSmallTimeWithFiniteTail g hTail
  have hsets : (∫⁻ t in Ioc (0:Real) 1,g t ∂volume) =
      ∫⁻ t in Ioo (0:Real) 1,g t ∂volume := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
  rw [hsets] at hsmall
  simp_rw [← hEq]
  exact hsmall.trans (by simpa [g,f,one_mul,neg_mul] using spitzerDiscountedIntegralDivergence f hf 1 zero_le_one)

-- Prove2me | solution 1 for Kyprianou.Ch06.snLaplaceExponentIntegratedTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:56:06.425501+00:00
-- url     : https://prove2.me/submissions/bc0dc5c1-dc13-4fc7-9ee7-4ba4d163f6ec

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_8e.hex_e3.Thm_AvramDividend_Classical_negative_levy_compensated_primitive_integrable
import Theorems.hex_f4.hex_03.Thm_AvramDividend_Classical_negative_levy_tail_finite_of_quadratic
import Theorems.hex_14.hex_d7.Thm_AvramDividend_Classical_original_negative_mark_compensation_outer_measure
import Theorems.hex_ca.hex_91.Thm_AvramDividend_Classical_negative_levy_real_tail_tonelli_outer_measure
set_option autoImplicit false
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hLarge : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) X.ν)
    (θ : ℝ) (hθ : 0 < θ) :
    IntegrableOn
      (fun t : ℝ => (1 - Real.exp (-θ * t)) * (X.ν (Iio (-t))).toReal)
      (Ioi (0 : ℝ)) ∧
    X.ψ θ / θ =
      X.c + X.σ ^ 2 * θ / 2 + (∫ y in Iic (-1 : ℝ), y ∂X.ν) +
      (∫ t in Ioi (0 : ℝ),
        (1 - Real.exp (-θ * t)) * (X.ν (Iio (-t))).toReal) := by
  have hFn := negative_levy_compensated_primitive_integrable
    X.ν X.ν_Ici X.ν_integrable hLarge θ hθ
  have hTailFin := negative_levy_tail_finite_of_quadratic
    X.ν X.ν_integrable
  have hTail := negative_levy_real_tail_tonelli_outer_measure
    X.ν X.ν_Ici hTailFin θ hθ hFn
  have hMark := original_negative_mark_compensation_outer_measure
    X.ν X.ν_Ici θ hθ hLarge hFn
  have hν : X.ν.restrict (Iio (0 : ℝ)) = X.ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp X.ν_Ici] with y hy
    exact lt_of_not_ge (by simpa only [mem_Ici] using hy)
  have hPsi : X.ψ θ =
      X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 + ∫ y : ℝ,
        (Real.exp (θ * y) - 1 -
          θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y) ∂X.ν := by
    simp [SpectrallyNegativeLevy.ψ, laplaceExponent, hν]
  refine ⟨hTail.1, ?_⟩
  rw [hPsi, hMark, hTail.2]
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  field_simp [hθ0]
  ring

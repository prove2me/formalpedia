-- Prove2me | solution 1 for Noba2021.Bridges.positiveAverageMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:25:05.223499+00:00
-- url     : https://prove2.me/submissions/67e13a38-44e4-41fa-97b8-5efd461aa98a

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (ε : ℝ) (hε : 0 < ε) :
    let S := Ioc ε (2*ε)
    let μ := ENNReal.ofReal (ε⁻¹) • (volume.restrict S : Measure ℝ)
    IsProbabilityMeasure μ ∧ (∀ᵐ s ∂μ, s∈S) ∧
    (∀ g : ℝ → ℝ, IntervalIntegrable g volume ε (2*ε) → Integrable g μ) ∧
    ∀ g : ℝ → ℝ, (∫ s, g s ∂μ)=(∫ s in ε..2*ε, g s)/ε := by
  dsimp only
  let S := Ioc ε (2*ε)
  let μ := ENNReal.ofReal (ε⁻¹) • (volume.restrict S : Measure ℝ)
  have he : ε ≤ 2*ε := by linarith
  have hc : ENNReal.ofReal (ε⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      Real.volume_Ioc,show 2*ε-ε=ε by ring,← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le),inv_mul_cancel₀ hε.ne',ENNReal.ofReal_one]
  · have H : ∀ᵐ s ∂(volume.restrict S : Measure ℝ), s ∈ S := ae_restrict_mem measurableSet_Ioc
    exact (Measure.ae_ennreal_smul_measure_iff (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε)))).mpr H
  · intro g hg
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le he).mp hg).smul_measure hc
  · intro g
    rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le),smul_eq_mul,
      intervalIntegral.integral_of_le he,div_eq_mul_inv,mul_comm]

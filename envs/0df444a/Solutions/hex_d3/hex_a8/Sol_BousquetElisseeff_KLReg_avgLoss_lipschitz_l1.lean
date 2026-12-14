-- Prove2me | solution 1 for BousquetElisseeff.KLReg.avgLoss_lipschitz_l1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:46.116554+00:00
-- url     : https://prove2.me/submissions/54e718e7-6d6a-4bd6-a028-283c85b5d9fb

import Mathlib
import Definitions.hex_0d.hex_75.Def_BousquetElisseeff_KLReg_IsDensity
import Definitions.hex_e8.hex_15.Def_BousquetElisseeff_KLReg_avgLoss

open MeasureTheory BousquetElisseeff.KLReg

theorem solution {Θ Z : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (r : Θ → Z → ℝ)
    (M : ℝ) (hr_meas : ∀ z, Measurable (fun θ => r θ z)) (hr : ∀ θ z, |r θ z| ≤ M)
    (g g' : Θ → ℝ) (hg : IsDensity μ g) (hg' : IsDensity μ g') (z : Z) :
    |avgLoss μ r g z - avgLoss μ r g' z| ≤ M * ∫ θ, |g θ - g' θ| ∂μ := by
  have hgi : Integrable g μ := integrable_of_integral_eq_one hg.2.2
  have hgi' : Integrable g' μ := integrable_of_integral_eq_one hg'.2.2
  have hb : ∀ᵐ θ ∂μ, ‖r θ z‖ ≤ M :=
    ae_of_all μ fun θ => by simpa only [Real.norm_eq_abs] using hr θ z
  have hrg := hgi.bdd_mul (hr_meas z).aestronglyMeasurable hb
  have hrg' := hgi'.bdd_mul (hr_meas z).aestronglyMeasurable hb
  unfold avgLoss
  rw [← integral_sub hrg hrg', ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hrg.sub hrg').abs ((hgi.sub hgi').abs.const_mul M) ?_)
  intro θ
  change |r θ z * g θ - r θ z * g' θ| ≤ M * |g θ - g' θ|
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hr θ z) (abs_nonneg _)

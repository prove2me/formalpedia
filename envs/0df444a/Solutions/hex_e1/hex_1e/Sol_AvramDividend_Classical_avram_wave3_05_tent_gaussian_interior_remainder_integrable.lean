-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave3_05_tent_gaussian_interior_remainder_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-31T09:22:08.404985+00:00
-- url     : https://prove2.me/submissions/b69bf08c-3c34-4843-b04b-89d859eac6d6

import Mathlib
import Theorems.hex_73.hex_d4.Thm_AvramDividend_Classical_avram_wave3_05_tent_convolution_measurable
import Theorems.hex_96.hex_ff.Thm_AvramDividend_Classical_avram_wave3_05_tent_local_interval_integrability
import Theorems.hex_52.hex_f9.Thm_AvramDividend_Classical_avram_wave3_05_tent_weighted_interval_domination
import Theorems.hex_04.hex_af.Thm_AvramDividend_Classical_avram_wave3_05_tent_pointwise_convolution
import Theorems.hex_3d.hex_02.Thm_AvramDividend_Classical_avram_wave3_05_tent_positive_tail_mass_bound

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set intervalIntegral

/-- Positive-reserve weighted Taylor integrability and sharp quadratic L1 bound. -/
theorem solution
    (F : ℝ → ℝ) (r θ : ℝ) (hr : 0 ≤ r) (hθ : 0 ≤ θ)
    (hFc : ContinuousOn F (Ioi (0 : ℝ)))
    (hFm : Measurable F)
    (hF : Integrable
      (fun u : ℝ => Real.exp (-θ * u) * |F u|) volume) :
    IntegrableOn
      (fun x : ℝ => Real.exp (-θ * x) *
        |∫ s in (0 : ℝ)..r, (r - s) * F (x - s)|)
      (Ioi r) volume ∧
    (∫ x in Ioi r, Real.exp (-θ * x) *
      |∫ s in (0 : ℝ)..r, (r - s) * F (x - s)|) ≤
      (r ^ 2 / 2) *
        (∫ u : ℝ, Real.exp (-θ * u) * |F u|) := by
  let H : ℝ → ℝ := fun u => Real.exp (-θ * u) * |F u|
  let K : ℝ → ℝ := (Ioc (0 : ℝ) r).indicator (fun s => r - s)
  let R : ℝ → ℝ := fun x => Real.exp (-θ * x) *
    |∫ s in (0 : ℝ)..r, (r - s) * F (x - s)|
  have hRmeas : Measurable R := by
    dsimp [R]
    have he : Measurable (fun x : ℝ => Real.exp (-θ * x)) := by
      fun_prop
    exact he.mul (avram_wave3_05_tent_convolution_measurable F hFm r hr).abs
  have hR0 (x : ℝ) : 0 ≤ R x := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hH0 (u : ℝ) : 0 ≤ H u := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hK : Integrable K volume := by
    dsimp [K]
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)
  have hconv : Integrable
      (MeasureTheory.convolution K H (ContinuousLinearMap.mul ℝ ℝ) volume)
      volume :=
    MeasureTheory.Integrable.integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) hK hF
  have hpoint (x : ℝ) (hx : x ∈ Ioi r) :
      R x ≤ MeasureTheory.convolution K H
        (ContinuousLinearMap.mul ℝ ℝ) volume x := by
    have hseg := avram_wave3_05_tent_local_interval_integrability F hFc r x θ hr hx
    have hd := avram_wave3_05_tent_weighted_interval_domination
      F x r θ hr hθ hseg.1 hseg.2
    have heq := avram_wave3_05_tent_pointwise_convolution H x r hr
    calc
      R x ≤ ∫ s in (0 : ℝ)..r,
        (r - s) * Real.exp (-θ * (x - s)) * |F (x - s)| := hd
      _ = ∫ s in (0 : ℝ)..r, (r - s) * H (x - s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        simp only [H]
        ring
      _ = MeasureTheory.convolution K H
        (ContinuousLinearMap.mul ℝ ℝ) volume x := heq.symm
  have hR : IntegrableOn R (Ioi r) volume := by
    apply hconv.integrableOn.mono_nonneg
      hRmeas.aestronglyMeasurable
    · exact Filter.Eventually.of_forall hR0
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hpoint x hx
  have hmono :
      (∫ x in Ioi r, R x) ≤
        ∫ x in Ioi r,
          MeasureTheory.convolution K H
            (ContinuousLinearMap.mul ℝ ℝ) volume x := by
    apply integral_mono_ae hR hconv.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpoint x hx
  exact ⟨hR, hmono.trans
    (avram_wave3_05_tent_positive_tail_mass_bound r hr H hF hH0)⟩

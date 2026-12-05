-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.contDiffOneOfContinuousSubcriticalRenewalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:01:40.428489+00:00
-- url     : https://prove2.me/submissions/a492eaa0-36ad-4f7c-b9f7-9c428dea2a93

import Theorems.hex_84.hex_ff.Thm_AvramDividend_Classical_causal_subunit_shifted_renewal_density_continuous_integrable_at_zero
import Theorems.hex_c1.hex_2a.Thm_AvramDividend_Classical_causal_subunit_any_real_recursion_power_bounds
import Theorems.hex_5a.hex_f3.Thm_AvramDividend_Classical_causal_full_convolution_powers_zero_nonpositive
import Theorems.hex_ea.hex_71.Thm_AvramDividend_Classical_causal_subunit_full_convolution_pointwise_integrable
import Theorems.hex_66.hex_7e.Thm_AvramDividend_Classical_causal_subunit_shifted_renewal_series_summable
import Theorems.hex_70.hex_ab.Thm_AvramDividend_Classical_nonnegative_real_causal_convolution_powers_density_identification
import Theorems.hex_1e.hex_4f.Thm_AvramDividend_Classical_renewal_measure_positive_interval_cumulative_eq_series_integral
import Theorems.hex_45.hex_56.Thm_AvramDividend_Classical_contDiffOn_one_const_add_intervalIntegral
import Mathlib.MeasureTheory.Integral.Prod

open AvramDividend.Classical MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (κ W : ℝ → ℝ) (ρ c : ℝ)
    (hρpos : 0 < ρ) (hρlt : ρ < 1)
    (hcont : ContinuousOn κ (Ioi (0 : ℝ)))
    (hκmeas : Measurable κ)
    (hanti : AntitoneOn κ (Ioi (0 : ℝ)))
    (hkzero : ∀ t : ℝ, t ≤ 0 → κ t = 0)
    (hkpos : ∀ t : ℝ, 0 ≤ κ t)
    (hkL1 : IntegrableOn κ (Ioi (0 : ℝ)) volume)
    (hmass : (∫ t in Ioi (0 : ℝ), κ t) = ρ)
    (M : ℕ → Measure ℝ)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n : ℕ, M (n + 1) =
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal (κ x))).conv (M n))
    (hW : ∀ x : ℝ, 0 < x →
      W x - W 0 = c * ((Measure.sum M) (Ioc (0 : ℝ) x)).toReal) :
    ContDiffOn ℝ 1 W (Ioi (0 : ℝ)) := by
  obtain ⟨F, hF0, hFrec, hRcont, hRint⟩ :=
    causal_subunit_shifted_renewal_density_continuous_integrable_at_zero
      κ ρ 1 hρpos hρlt hcont hanti hkzero (fun x _ => hkpos x) hkL1 hmass
  obtain ⟨_hint, _hFint, hFpos', hFbound⟩ := causal_subunit_any_real_recursion_power_bounds
      κ ρ F hρpos hρlt hcont hanti hkzero (fun x _ => hkpos x) hkL1 hmass hF0 hFrec
  have hFz := causal_full_convolution_powers_zero_nonpositive κ F hkzero hF0 hFrec
  have hFpos (n : ℕ) (x : ℝ) : 0 ≤ F n x := by
    rcases le_total 0 x with hp | hn
    · exact hFpos' n x hp
    · rw [hFz n x hn]
  have hFm (n : ℕ) : Measurable (F n) := by
    induction n with
    | zero => simpa [hF0] using hκmeas
    | succ n ih =>
      rw [hFrec n]
      have hm : Measurable (fun p : ℝ × ℝ => κ p.2 * F n (p.1 - p.2)) :=
        (hκmeas.comp measurable_snd).mul (ih.comp (measurable_fst.sub measurable_snd))
      exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hintP := causal_subunit_full_convolution_pointwise_integrable κ ρ F
      hρpos hρlt hcont hanti hkzero (fun x _ => hkpos x) hkL1 hmass hF0 hFrec
  have hFs := causal_subunit_shifted_renewal_series_summable κ F ρ hρpos hρlt
      hkzero hF0 hFrec hFpos' hFbound
  have hSucc : ∀ n : ℕ, M (n + 1) = volume.withDensity (fun x : ℝ => ENNReal.ofReal (F n x)) := by
    have hbase : M (0 + 1) = volume.withDensity (fun x : ℝ => ENNReal.ofReal (κ x)) := by
      rw [hMrec 0, hM0, Measure.conv_dirac_zero]
    exact nonnegative_real_causal_convolution_powers_density_identification κ F
      (fun n => M (n+1)) hkpos hFpos hκmeas hFm hintP hF0 hFrec hbase
      (fun n => by simpa only [Nat.add_assoc] using hMrec (n+1))
  let R := fun x : ℝ => ∑' n : ℕ, if n = 0 then (0 : ℝ) else F (n - 1) x
  have hInt (x : ℝ) (hx : 0 < x) : IntervalIntegrable R volume 0 x := by
    simpa [R] using hRint x hx
  have hRC : ContinuousOn (fun x : ℝ => c * R x) (Ioi 0) :=
    continuousOn_const.mul hRcont
  have hIC (x : ℝ) (hx : 0 < x) : IntervalIntegrable (fun y : ℝ => c * R y) volume 0 x :=
    (hInt x hx).const_mul c
  refine (contDiffOn_one_const_add_intervalIntegral _ (W 0) hRC hIC).congr ?_
  intro x hx
  have heq := renewal_measure_positive_interval_cumulative_eq_series_integral F M
    hFpos hFm hFs hM0 hSucc x hx.le (hInt x hx)
  have hW' := hW x hx
  rw [heq] at hW'
  rw [intervalIntegral.integral_const_mul]
  change W x = W 0 + c * (∫ y in (0 : ℝ)..x, R y)
  linarith



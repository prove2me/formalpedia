-- Prove2me | solution 1 for Noba2018.Periodic.compactInverseMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:02:28.612406+00:00
-- url     : https://prove2.me/submissions/db5fe9f9-b7d3-4055-8a56-6e9219572728

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The inverse moment of the positive-frequency scale measure is recovered
by genuine monotone convergence at zero Stieltjes parameter. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (R : ℝ → ℝ) (a l : ℝ) (ha : 0 < a)
    (hlim : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 l))
    (hR : ∀ s > 0, s ≠ a → (R s-R a)/(s-a) = -(∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ)) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) = (l-R a)/a := by
  let ν := μ.restrict (Ioi (0 : ℝ))
  let s (n : ℕ) := a*((n:ℝ)+2)⁻¹
  let F (n : ℕ) (t : ℝ) := (s n+t)⁻¹
  let B (t : ℝ) := t⁻¹
  have hν : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hs0 (n : ℕ) : 0 < s n := by unfold s; positivity
  have hsA (n : ℕ) : s n < a := by
    change a*((n:ℝ)+2)⁻¹ < a
    apply mul_lt_of_lt_one_right ha
    apply (inv_lt_one₀ (by positivity : 0 < (n:ℝ)+2)).2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsM : Antitone s := by
    intro i j hij
    unfold s
    refine mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).2 ?_) ha.le
    exact add_le_add_left (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij) _
  have hsLim : Tendsto s atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [s, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp H).const_mul a
  have hsLim' : Tendsto s atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hsLim (Eventually.of_forall hs0)
  have hfM (n : ℕ) : Measurable (F n) := by unfold F; fun_prop
  have hfI (n : ℕ) : Integrable (F n) ν := by
    refine (integrable_const (s n)⁻¹ (μ := ν)).mono' (hfM n).aestronglyMeasurable ?_
    filter_upwards [hν] with t ht
    have hp : 0 < s n+t := add_pos (hs0 n) ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_le_inv₀ hp (hs0 n)]
    linarith
  have hfN (n : ℕ) : 0 ≤ᵐ[ν] F n := hν.mono fun t ht => inv_nonneg.mpr (add_pos (hs0 n) ht).le
  have hfL : Tendsto (fun n => ∫ t, F n t ∂ν) atTop (𝓝 ((l-R a)/a)) := by
    have H := ((hlim.comp hsLim').sub_const (R a)).div
      (hsLim.const_sub a) (by simpa using ha.ne')
    have hH : Tendsto (fun n => (R (s n)-R a)/(a-s n)) atTop (𝓝 ((l-R a)/a)) := by
      simpa only [Function.comp_apply,Pi.div_def,sub_zero] using H
    apply hH.congr
    intro n
    have he := hR (s n) (hs0 n) (hsA n).ne
    change (R (s n)-R a)/(s n-a) = -(∫ t, F n t ∂ν) at he
    rw [show a-s n = -(s n-a) by ring, div_neg, he, neg_neg]
  have hbn : 0 ≤ᵐ[ν] B := hν.mono fun t ht => inv_nonneg.mpr ht.le
  have hLim1 : Tendsto (fun n => ∫⁻ t, ENNReal.ofReal (F n t) ∂ν) atTop
      (𝓝 (∫⁻ t, ENNReal.ofReal (B t) ∂ν)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (ENNReal.measurable_ofReal.comp (hfM n)).aemeasurable) ?_ ?_
    · filter_upwards [hν] with t ht
      intro i j hij
      exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (add_pos (hs0 i) ht) (add_pos (hs0 j) ht)).2
        (add_le_add_left (hsM hij) _))
    · filter_upwards [hν] with t ht
      have H : Tendsto (fun n => F n t) atTop (𝓝 (B t)) := by
        simpa only [F,B,zero_add] using (hsLim.add_const t).inv₀ (by simpa using ht.ne')
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
  have hLim2 : Tendsto (fun n => ∫⁻ t, ENNReal.ofReal (F n t) ∂ν) atTop
      (𝓝 (ENNReal.ofReal ((l-R a)/a))) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hfL
    apply H.congr
    intro n
    exact ofReal_integral_eq_lintegral_ofReal (hfI n) (hfN n)
  have hID := tendsto_nhds_unique hLim1 hLim2
  have hBm : Measurable B := by unfold B; fun_prop
  have hBf : Integrable B ν :=
    ⟨hBm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hbn).2 (by rw [hID]; exact ENNReal.ofReal_lt_top)⟩
  have hnn := ge_of_tendsto hfL (Eventually.of_forall fun n => integral_nonneg_of_ae (hfN n))
  rw [← ofReal_integral_eq_lintegral_ofReal hBf hbn] at hID
  exact ⟨hBf,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hbn) hnn).1 hID⟩

#print axioms solution

-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_7_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T08:33:19.67148+00:00
-- url     : https://prove2.me/submissions/ab0b0eda-9555-4ae6-aa55-1edac57516da

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_7_6`

Title: The second Landen transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.7.6, p. 353, unnumbered.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
open Filter Set intervalIntegral
open scoped Topology BigOperators Interval
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (x alpha beta : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha < Real.pi / 2)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ Real.pi / 2)
    (hc : Real.cos (beta - alpha) ≠ 0)
    (h : Real.tan (beta - alpha) = Real.sqrt (1 - x ^ 2) * Real.tan alpha) :
    ch15Elliptic (x ^ 2) 0 alpha =
      1 / (1 + Real.sqrt (1 - x ^ 2)) *
        ch15Elliptic (((1 - Real.sqrt (1 - x ^ 2)) /
          (1 + Real.sqrt (1 - x ^ 2))) ^ 2) 0 beta := by
  let k : ℝ := Real.sqrt (1 - x ^ 2)
  let mm : ℝ := ((1 - k) / (1 + k)) ^ 2
  let B : ℝ → ℝ := fun t => t + Real.arctan (k * Real.tan t)
  have hx2 : x ^ 2 < 1 := by nlinarith
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hk0 : 0 < k := by
    dsimp only [k]
    exact Real.sqrt_pos.2 h1mx2
  have hk1 : k < 1 := by
    dsimp only [k]
    rw [Real.sqrt_lt' zero_lt_one]
    nlinarith
  have hk1' : 0 < 1 + k := by linarith
  have hrat0 : 0 < (1 - k) / (1 + k) := by positivity
  have hrat1 : (1 - k) / (1 + k) < 1 := by
    rw [div_lt_one hk1']
    linarith
  have hmm0 : 0 ≤ mm := by dsimp only [mm]; positivity
  have hmm1 : mm < 1 := by
    dsimp only [mm]
    rw [sq_lt_one_iff₀ hrat0.le]
    exact hrat1
  have hB0 : B 0 = 0 := by
    dsimp only [B]
    simp
  have hbeta_gt : -(Real.pi / 2) < beta - alpha := by linarith
  have hbeta_le : beta - alpha ≤ Real.pi / 2 := by linarith
  have hbeta_lt : beta - alpha < Real.pi / 2 := by
    exact lt_of_le_of_ne hbeta_le (by
      intro heq
      apply hc
      rw [heq]
      exact Real.cos_pi_div_two)
  have hBalpha : B alpha = beta := by
    dsimp only [B, k] at h ⊢
    have har := Real.arctan_tan hbeta_gt hbeta_lt
    have : Real.arctan (Real.sqrt (1 - x ^ 2) * Real.tan alpha) = beta - alpha := by
      rw [← h, har]
    linarith
  have hDpos : ∀ t : ℝ, 0 < Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 := by
    intro t
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
      rw [add_comm]; exact Real.sin_sq_add_cos_sq t
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero (ne_of_gt hk0)
    have hk2' : k ^ 2 < 1 := by nlinarith
    have e : Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 =
        k ^ 2 + (1 - k ^ 2) * Real.cos t ^ 2 := by
      linear_combination k ^ 2 * hcs
    have hnn : 0 ≤ (1 - k ^ 2) * Real.cos t ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    rw [e]; linarith
  have hcos_pos : ∀ t ∈ Icc 0 alpha, 0 < Real.cos t := by
    intro t ht
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, ha0], by linarith [ht.2, ha1]⟩
  have hBderiv : ∀ t ∈ Icc 0 alpha,
      HasDerivAt B (1 + k / (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2)) t := by
    intro t ht
    have hct : Real.cos t ≠ 0 := ne_of_gt (hcos_pos t ht)
    have hD : Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 ≠ 0 := ne_of_gt (hDpos t)
    have h1 : HasDerivAt (fun t : ℝ => k * Real.tan t) (k * (1 / Real.cos t ^ 2)) t :=
      (Real.hasDerivAt_tan hct).const_mul k
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (k * Real.tan t))
        ((1 / (1 + (k * Real.tan t) ^ 2)) * (k * (1 / Real.cos t ^ 2))) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_arctan (k * Real.tan t)).comp t h1
    have h3 : HasDerivAt B (1 + (1 / (1 + (k * Real.tan t) ^ 2)) * (k * (1 / Real.cos t ^ 2))) t := by
      dsimp only [B]
      exact (hasDerivAt_id t).add h2
    have hderiv_eq : (1 / (1 + (k * Real.tan t) ^ 2)) * (k * (1 / Real.cos t ^ 2))
        = k / (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hct, hD]
    rw [hderiv_eq] at h3
    exact h3
  have hsinB : ∀ t ∈ Icc 0 alpha,
      Real.sin (B t) = (1 + k) * Real.sin t * Real.cos t /
        Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) := by
    intro t ht
    have hct : 0 < Real.cos t := hcos_pos t ht
    have hD : 0 < Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 := hDpos t
    have hsqrtD : 0 < Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) := Real.sqrt_pos.2 hD
    have hsqrt : Real.sqrt (1 + (k * Real.tan t) ^ 2) =
        Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) / Real.cos t := by
      rw [Real.tan_eq_sin_div_cos]
      have hsq : 1 + (k * (Real.sin t / Real.cos t)) ^ 2 =
          (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) / Real.cos t ^ 2 := by
        field_simp [ne_of_gt hct]
      rw [hsq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (le_of_lt hct)]
    dsimp only [B]
    rw [Real.sin_add, Real.sin_arctan, Real.cos_arctan, hsqrt, Real.tan_eq_sin_div_cos]
    field_simp [ne_of_gt hct, ne_of_gt hsqrtD]
  have hroot : ∀ t ∈ Icc 0 alpha,
      Real.sqrt (1 - mm * Real.sin (B t) ^ 2) =
        (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 + k) /
          ((1 + k) * Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2)) := by
    intro t ht
    have hct : 0 < Real.cos t := hcos_pos t ht
    have hD : 0 < Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 := hDpos t
    have hsqrtD : 0 < Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) := Real.sqrt_pos.2 hD
    have hsB := hsinB t ht
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
      rw [add_comm]; exact Real.sin_sq_add_cos_sq t
    have hsq : 1 - mm * Real.sin (B t) ^ 2 =
        ((Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 + k) /
          ((1 + k) * Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2))) ^ 2 := by
      rw [hsB]
      dsimp only [mm]
      have hDne : Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 ≠ 0 := ne_of_gt hD
      have hsqrtDne : Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) ≠ 0 := ne_of_gt hsqrtD
      have hsqD : Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) ^ 2 =
          Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 := Real.sq_sqrt (le_of_lt hD)
      have hkey : (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) * (1 + k) ^ 2 -
          (1 - k) ^ 2 * Real.sin t ^ 2 * Real.cos t ^ 2 * (1 + k) ^ 2 =
          (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 + k) ^ 2 := by
        have hb2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [hcs]
        rw [hb2]
        ring
      rw [div_pow, div_pow, mul_pow, mul_pow, hsqD]
      field_simp [hk1', hDne, hsqrtDne]
      nlinarith [hkey]
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hderiv : ∀ t ∈ Icc 0 alpha,
      HasDerivAt (fun t => ch15Elliptic mm 0 (B t) / (1 + k))
        (1 / Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2)) t := by
    intro t ht
    have hf_cont : Continuous (fun u : ℝ => 1 / Real.sqrt (1 - mm * Real.sin u ^ 2)) := by
      apply Continuous.div continuous_const
      · fun_prop
      · intro u
        have hs : Real.sin u ^ 2 ≤ 1 := Real.sin_sq_le_one u
        have : 0 < 1 - mm * Real.sin u ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hs hmm0, hmm1]
        exact ne_of_gt (Real.sqrt_pos.2 this)
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 (B t))
      (hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
      (hf_cont.continuousAt)
    have hcomp : HasDerivAt (fun t => ch15Elliptic mm 0 (B t))
        ((1 / Real.sqrt (1 - mm * Real.sin (B t) ^ 2)) *
          (1 + k / (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2))) t := by
      simpa only [Function.comp_def, ch15Elliptic] using hi.comp t (hBderiv t ht)
    have hroot' := hroot t ht
    have hD' := hDpos t
    have hx2eq : x ^ 2 = 1 - k ^ 2 := by
      dsimp only [k]
      rw [Real.sq_sqrt h1mx2.le]
      ring
    have hDx : Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 =
        1 - (1 - k ^ 2) * Real.sin t ^ 2 := by
      have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
        rw [add_comm]; exact Real.sin_sq_add_cos_sq t
      linear_combination hcs
    have hval : (1 / Real.sqrt (1 - mm * Real.sin (B t) ^ 2)) *
        (1 + k / (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2)) =
        (1 + k) / Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2) := by
      rw [hroot', hx2eq]
      have hsqrtD : 0 < Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) := Real.sqrt_pos.2 hD'
      have hDk : Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 + k ≠ 0 := by positivity
      have h1 : 1 / ((Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 + k) /
          ((1 + k) * Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2))) =
          (1 + k) * Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) /
            (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 + k) := by
        field_simp [ne_of_gt hk1', hDk, ne_of_gt hsqrtD]
      rw [h1]
      have h2 : (1 + k) * Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) /
            (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 + k) *
          (1 + k / (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2)) =
          (1 + k) * Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) /
            (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) := by
        field_simp [ne_of_gt hk1', hDk, ne_of_gt hD']
      rw [h2]
      have h3 : (1 + k) * Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) /
            (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) =
          (1 + k) / Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) := by
        rw [div_eq_div_iff (ne_of_gt hD') (ne_of_gt hsqrtD)]
        have hs2 : Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) *
            Real.sqrt (Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2) =
            Real.cos t ^ 2 + k ^ 2 * Real.sin t ^ 2 := by
          rw [← sq, Real.sq_sqrt (le_of_lt hD')]
        linear_combination (1 + k) * hs2
      rw [h3, hDx]
    rw [hval] at hcomp
    have hfinal := hcomp.div_const (1 + k)
    have hdiv : ((1 + k) / Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2)) / (1 + k) =
        1 / Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2) := by
      field_simp [ne_of_gt hk1']
    rw [hdiv] at hfinal
    exact hfinal
  have hcont : ContinuousOn (fun t => ch15Elliptic mm 0 (B t) / (1 + k)) (Icc 0 alpha) := by
    intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2))
      volume 0 alpha := by
    apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const
    · fun_prop
    · intro t
      have hs : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
      have : 0 < 1 - x ^ 2 * Real.sin t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x), hx2]
      exact ne_of_gt (Real.sqrt_pos.2 this)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha0 hcont
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩) hint
  rw [hBalpha, hB0] at hftc
  have hzero : ch15Elliptic mm 0 0 = 0 := by
    simp [ch15Elliptic]
  rw [hzero, zero_div, sub_zero] at hftc
  have hgoal : ch15Elliptic (x ^ 2) 0 alpha = ch15Elliptic mm 0 beta / (1 + k) := hftc
  rw [hgoal]
  dsimp only [k, mm]
  ring


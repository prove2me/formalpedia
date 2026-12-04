-- Prove2me | solution 1 for MinModulusMission.ordered_window_quartic_integral_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-15T17:28:22.005859+00:00
-- url     : https://prove2.me/submissions/fdc89099-1641-4ec9-8c48-1d4e7c7d446d

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
Elementary bounds for the two quartic-exponential integrals used by the
ordered-window certificate for Lemma B. These are analytic lemmas; the
set-pair probability argument is a separate remaining formalization.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped Interval

namespace WindowIntegral

noncomputable def I0 (s : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-((11 / 18 : ℝ) * s * u ^ 4))

noncomputable def I2 (s : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..(1 / 2), u ^ 2 * Real.exp (-((11 / 18 : ℝ) * s * u ^ 4))

theorem exp_neg_cubic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x + x ^ 2 / 2 - (2 / 9 : ℝ) * x ^ 3 ≤ Real.exp (-x) := by
  have h := Real.exp_bound (x := -x) (n := 3) (by simpa [abs_of_nonneg h0]) (by norm_num)
  norm_num [Finset.sum_range_succ, abs_of_nonneg h0] at h
  have hl := (abs_le.mp h).1
  nlinarith

theorem I0_nonneg (s : ℝ) : 0 ≤ I0 s := by
  unfold I0
  have h : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-((11 / 18 : ℝ) * s * u ^ 4)) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => (Real.exp_pos _).le)
  positivity

theorem I2_nonneg (s : ℝ) : 0 ≤ I2 s := by
  unfold I2
  have h : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), u ^ 2 * Real.exp (-((11 / 18 : ℝ) * s * u ^ 4)) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => by positivity)
  positivity

theorem I0_linear (s : ℝ) : 1 - (11 / 1440 : ℝ) * s ≤ I0 s := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1 / 2)
    (f := fun u => 1 - (11 / 18 : ℝ) * s * u ^ 4)
    (g := fun u => Real.exp (-((11 / 18 : ℝ) * s * u ^ 4)))
    (by norm_num) (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)
    (fun u _ => by linarith [Real.add_one_le_exp (-((11 / 18 : ℝ) * s * u ^ 4))])
  have hi : (∫ u in (0 : ℝ)..(1 / 2), 1 - (11 / 18 : ℝ) * s * u ^ 4) =
      1 / 2 - (11 / 2880 : ℝ) * s := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [intervalIntegral.integral_const_mul, integral_pow]
    <;> ring
  rw [hi] at h
  unfold I0
  linarith

theorem I2_linear (s : ℝ) : 1 / 12 - (11 / 8064 : ℝ) * s ≤ I2 s := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1 / 2)
    (f := fun u => u ^ 2 - (11 / 18 : ℝ) * s * u ^ 6)
    (g := fun u => u ^ 2 * Real.exp (-((11 / 18 : ℝ) * s * u ^ 4)))
    (by norm_num) (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop) (fun u _ => by
      have he := mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (-((11 / 18 : ℝ) * s * u ^ 4))) (sq_nonneg u)
      nlinarith)
  have hi : (∫ u in (0 : ℝ)..(1 / 2), u ^ 2 - (11 / 18 : ℝ) * s * u ^ 6) =
      1 / 24 - (11 / 16128 : ℝ) * s := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [intervalIntegral.integral_const_mul, integral_pow]
    <;> ring
  rw [hi] at h
  unfold I2
  linarith

theorem phi1_small {s : ℝ} (h0 : 0 ≤ s) (h32 : s ≤ 32) :
    (397 / 384 : ℝ) ≤ I0 s + (5 / 12 + s / 3) * I2 s := by
  have h := mul_le_mul_of_nonneg_left (I2_linear s)
    (show 0 ≤ (5 / 12 : ℝ) + s / 3 by positivity)
  have hs := mul_nonneg h0 (sub_nonneg.mpr h32)
  nlinarith [I0_linear s]

theorem phi0_small {s : ℝ} (h4 : 4 ≤ s) (h32 : s ≤ 32) :
    (397 / 384 : ℝ) ≤ I0 s + s / 4 * I2 s := by
  have h := mul_le_mul_of_nonneg_left (I2_linear s)
    (show 0 ≤ s / 4 by linarith)
  have hs := mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h32)
  nlinarith [I0_linear s]

noncomputable def lowerPoly (K u : ℝ) : ℝ :=
  1 - K * u ^ 4 + K ^ 2 / 2 * u ^ 8 - (2 / 9 : ℝ) * K ^ 3 * u ^ 12

theorem lowerPoly_integral (K r : ℝ) :
    (∫ u in (0 : ℝ)..r, lowerPoly K u) =
      r - K * r ^ 5 / 5 + K ^ 2 * r ^ 9 / 18 - 2 * K ^ 3 * r ^ 13 / 117 := by
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [lowerPoly, intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  norm_num
  ring

theorem lowerPoly_weighted_integral (K r : ℝ) :
    (∫ u in (0 : ℝ)..r, u ^ 2 * lowerPoly K u) =
      r ^ 3 / 3 - K * r ^ 7 / 7 + K ^ 2 * r ^ 11 / 22 - 2 * K ^ 3 * r ^ 15 / 135 := by
  have he (u : ℝ) : u ^ 2 * lowerPoly K u =
      u ^ 2 - K * u ^ 6 + K ^ 2 / 2 * u ^ 10 - (2 / 9 : ℝ) * K ^ 3 * u ^ 14 := by
    unfold lowerPoly
    ring
  simp only [he]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem lowerPoly_le_exp {q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (huq : u ≤ 1 / q) :
    lowerPoly (q ^ 4) u ≤ Real.exp (-(q ^ 4 * u ^ 4)) := by
  have hqu : 0 ≤ q * u := mul_nonneg hq.le hu
  have hqu1 : q * u ≤ 1 := by
    have h := (le_div_iff₀ hq).mp huq
    nlinarith
  have hp : (q * u) ^ 4 ≤ 1 := by
    simpa using pow_le_pow_left₀ hqu hqu1 4
  have h := exp_neg_cubic (pow_nonneg hqu 4) hp
  convert h using 1
  · unfold lowerPoly
    ring
  · congr 1
    ring

theorem large_moments {s q : ℝ} (hq : 2 ≤ q) (he : q ^ 4 = (11 / 18 : ℝ) * s) :
    (109 / 65 : ℝ) ≤ q * I0 s ∧ (4597 / 10395 : ℝ) ≤ q ^ 3 * I2 s := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hr0 : 0 ≤ 1 / q := by positivity
  have hr : 1 / q ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hq0).mpr
    linarith
  have h0 := intervalIntegral.integral_mono_on (μ := volume) hr0
    (f := fun u => lowerPoly (q ^ 4) u)
    (g := fun u => Real.exp (-(q ^ 4 * u ^ 4)))
    (by apply Continuous.intervalIntegrable; unfold lowerPoly; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (fun u hu => lowerPoly_le_exp hq0 hu.1 hu.2)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hr0
    (f := fun u => u ^ 2 * lowerPoly (q ^ 4) u)
    (g := fun u => u ^ 2 * Real.exp (-(q ^ 4 * u ^ 4)))
    (by apply Continuous.intervalIntegrable; unfold lowerPoly; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (fun u hu => mul_le_mul_of_nonneg_left (lowerPoly_le_exp hq0 hu.1 hu.2) (sq_nonneg u))
  have h0' := intervalIntegral.integral_mono_interval (μ := volume) (f := fun u =>
    Real.exp (-(q ^ 4 * u ^ 4))) (le_refl (0 : ℝ)) hr0 hr
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have h2' := intervalIntegral.integral_mono_interval (μ := volume) (f := fun u =>
    u ^ 2 * Real.exp (-(q ^ 4 * u ^ 4))) (le_refl (0 : ℝ)) hr0 hr
    (Filter.Eventually.of_forall fun u => by positivity)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have hp0 : q * (2 * ∫ u in (0 : ℝ)..(1 / q), lowerPoly (q ^ 4) u) = 109 / 65 := by
    rw [lowerPoly_integral]
    field_simp
    <;> ring
  have hp2 : q ^ 3 * (2 * ∫ u in (0 : ℝ)..(1 / q), u ^ 2 * lowerPoly (q ^ 4) u) =
      4597 / 10395 := by
    rw [lowerPoly_weighted_integral]
    field_simp
    <;> ring
  constructor
  · have h := mul_le_mul_of_nonneg_left (h0.trans h0') hq0.le
    unfold I0
    rw [← he]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (h2.trans h2') (pow_nonneg hq0.le 3)
    unfold I2
    rw [← he]
    nlinarith

theorem phi_large_of_root {s q : ℝ} (hq : 2 ≤ q)
    (he : q ^ 4 = (11 / 18 : ℝ) * s) :
    (397 / 384 : ℝ) ≤ I0 s + s / 4 * I2 s := by
  have hq0 : 0 < q := by linarith
  obtain ⟨h0, h2⟩ := large_moments hq he
  have hs : s = (18 / 11 : ℝ) * q ^ 4 := by linarith
  have hquad : (397 / 384 : ℝ) * q ≤ 109 / 65 + (4597 / 25410 : ℝ) * q ^ 2 := by
    nlinarith [sq_nonneg (q - 3)]
  have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (9 / 22 : ℝ) * q ^ 2 by positivity)
  have hm' : (4597 / 25410 : ℝ) * q ^ 2 ≤ q * s / 4 * I2 s := by
    calc
      _ ≤ (9 / 22 : ℝ) * q ^ 2 * (q ^ 3 * I2 s) := by nlinarith [hm]
      _ = _ := by rw [hs]; ring
  apply (mul_le_mul_iff_right₀ hq0).mp
  nlinarith

theorem phi_large {s : ℝ} (hs : 32 ≤ s) :
    (397 / 384 : ℝ) ≤ I0 s + s / 4 * I2 s := by
  let r := Real.sqrt ((11 / 18 : ℝ) * s)
  let q := Real.sqrt r
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (11 / 18 : ℝ) * s := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr0
  have hr4 : 4 ≤ r := by nlinarith
  have hq : 2 ≤ q := by nlinarith
  apply phi_large_of_root hq
  nlinarith [sq_nonneg (q ^ 2 - r)]

/-- The entire positive-excess analytic bound, with no numerical subdivision. -/
theorem phi1 {s : ℝ} (hs : 0 ≤ s) :
    (397 / 384 : ℝ) ≤ I0 s + (5 / 12 + s / 3) * I2 s := by
  by_cases h : s ≤ 32
  · exact phi1_small hs h
  · have hm := mul_nonneg (show 0 ≤ (5 / 12 : ℝ) + s / 12 by positivity) (I2_nonneg s)
    nlinarith [phi_large (le_of_not_ge h)]

/-- The entire zero-excess analytic bound, except the separately exact type (1,1). -/
theorem phi0 {s : ℝ} (hs : 4 ≤ s) :
    (397 / 384 : ℝ) ≤ I0 s + s / 4 * I2 s := by
  by_cases h : s ≤ 32
  · exact phi0_small hs h
  · exact phi_large (le_of_not_ge h)


end WindowIntegral

theorem solution :
    let J0 : ℝ → ℝ := fun s =>
      2 * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-((11 / 18 : ℝ) * s * u ^ 4))
    let J2 : ℝ → ℝ := fun s =>
      2 * ∫ u in (0 : ℝ)..(1 / 2), u ^ 2 * Real.exp (-((11 / 18 : ℝ) * s * u ^ 4))
    (∀ s : ℝ, 0 ≤ s → (397 / 384 : ℝ) ≤ J0 s + (5 / 12 + s / 3) * J2 s) ∧
    (∀ s : ℝ, 4 ≤ s → (397 / 384 : ℝ) ≤ J0 s + s / 4 * J2 s) := by
  change (∀ s : ℝ, 0 ≤ s → (397 / 384 : ℝ) ≤ WindowIntegral.I0 s +
      (5 / 12 + s / 3) * WindowIntegral.I2 s) ∧
    (∀ s : ℝ, 4 ≤ s → (397 / 384 : ℝ) ≤ WindowIntegral.I0 s + s / 4 * WindowIntegral.I2 s)
  exact ⟨fun _ hs => WindowIntegral.phi1 hs, fun _ hs => WindowIntegral.phi0 hs⟩

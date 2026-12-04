-- Prove2me | solution 1 for Kyprianou.Ch07.renewalBandIntegratedKernelComparisonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:09:48.616718+00:00
-- url     : https://prove2.me/submissions/a89dbb3d-1dae-4dc8-bd50-9b552f5494b0

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set

set_option autoImplicit false


/-- The half-open renewal-band estimate yields the exact shape of the
convolution needed in the inverse Vigon calculation. The lower bound uses
only the first half of the available integration range; no continuity or
concavity of the truncated jump functional is required. -/
theorem solution
    (W A : ℝ → ℝ) (c C x t : ℝ)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (ht : 0 < t)
    (hWmono : Monotone W) (hAmono : Monotone A)
    (hWnon : ∀ y : ℝ, 0 ≤ y → 0 ≤ W y)
    (hApos : ∀ y : ℝ, 0 < y → 0 < A y)
    (hBand : ∀ y : ℝ, 0 < y → c * y / A y ≤ W y ∧ W y ≤ C * y / A y) :
    (c / 4) * (t * min x t / A t) ≤ (∫ u in (0 : ℝ)..min x t, W (t-u)) ∧
    (∫ u in (0 : ℝ)..min x t, W (t-u)) ≤ C * (t * min x t / A t) := by
  let b : ℝ := min x t
  let m : ℝ := min x (t / 2)
  let g (u : ℝ) : ℝ := W (t-u)
  let d : ℝ := c * (t / 2) / A t
  have ht2 : 0 < t / 2 := half_pos ht
  have ht2t : t / 2 ≤ t := half_le_self ht.le
  have hb : 0 ≤ b := le_min hx ht.le
  have hm : 0 ≤ m := le_min hx ht2.le
  have hbt : b ≤ t := min_le_right _ _
  have hmb : m ≤ b := le_min (min_le_left _ _) ((min_le_right _ _).trans ht2t)
  have hb2m : b / 2 ≤ m := by
    apply le_min
    · exact (half_le_self hb).trans (min_le_left _ _)
    · exact div_le_div_of_nonneg_right hbt (by norm_num)
  have hAnti : Antitone g := fun _ _ huv => hWmono (sub_le_sub_left huv _)
  have hInt (a z : ℝ) : IntervalIntegrable g volume a z := hAnti.intervalIntegrable
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hc ht2.le) (hApos t ht).le
  have hWm : d ≤ W (t / 2) :=
    (div_le_div_of_nonneg_left (mul_nonneg hc ht2.le)
      (hApos _ ht2) (hAmono ht2t)).trans (hBand _ ht2).1
  have hlowPoint (u : ℝ) (hu : u ∈ Icc (0 : ℝ) m) : d ≤ g u := by
    have hu' : u ≤ t / 2 := hu.2.trans (min_le_right _ _)
    have hm' : t / 2 ≤ t-u := by linarith
    exact hWm.trans (hWmono hm')
  have hlowInt : (∫ _u in (0 : ℝ)..m, d) ≤ ∫ u in (0 : ℝ)..m, g u :=
    intervalIntegral.integral_mono_on hm intervalIntegrable_const (hInt 0 m) hlowPoint
  have htail : 0 ≤ ∫ u in m..b, g u :=
    intervalIntegral.integral_nonneg hmb (fun u hu =>
      hWnon _ (sub_nonneg.mpr (hu.2.trans hbt)))
  have hplus := intervalIntegral.integral_add_adjacent_intervals (hInt 0 m) (hInt m b)
  have hinc : (∫ u in (0 : ℝ)..m, g u) ≤ ∫ u in (0 : ℝ)..b, g u :=
    (le_add_of_nonneg_right htail).trans_eq hplus
  have hup : (∫ u in (0 : ℝ)..b, g u) ≤ ∫ _u in (0 : ℝ)..b, W t :=
    intervalIntegral.integral_mono_on hb (hInt 0 b) intervalIntegrable_const
      (fun u hu => hWmono (sub_le_self _ hu.1))
  change (c / 4) * (t * b / A t) ≤ (∫ u in (0 : ℝ)..b, g u) ∧
    (∫ u in (0 : ℝ)..b, g u) ≤ C * (t * b / A t)
  constructor
  · calc
      (c / 4) * (t * b / A t) = (b / 2) * d := by
        dsimp [d]
        ring
      _ ≤ m * d := mul_le_mul_of_nonneg_right hb2m hd
      _ = ∫ _u in (0 : ℝ)..m, d := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ ∫ u in (0 : ℝ)..m, g u := hlowInt
      _ ≤ ∫ u in (0 : ℝ)..b, g u := hinc
  · calc
      (∫ u in (0 : ℝ)..b, g u) ≤ ∫ _u in (0 : ℝ)..b, W t := hup
      _ = b * W t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ b * (C * t / A t) := mul_le_mul_of_nonneg_left (hBand t ht).2 hb
      _ = C * (t * b / A t) := by ring



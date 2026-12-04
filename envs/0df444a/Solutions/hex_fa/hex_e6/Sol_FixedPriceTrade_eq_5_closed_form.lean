-- Prove2me | solution 1 for FixedPriceTrade.eq_5_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:55:50.098171+00:00
-- url     : https://prove2.me/submissions/7aed72ae-f067-4f54-9b87-5926e3f4d8e8

import Mathlib
import Definitions.hex_9f.hex_66.Def_FixedPriceTrade_SCurve


open Set Real FixedPriceTrade

theorem solution : ∀ C ∈ Ioo (1 / 4 : ℝ) (1 / 2), Ical C = IArctan C := by
  intro C hC
  obtain ⟨h1, h2⟩ := hC
  set w := Real.sqrt (C - 1 / 4) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw2 : w ^ 2 = C - 1 / 4 := Real.sq_sqrt (by linarith)
  have hC0 : 0 < C := by linarith
  have hD : ∀ r : ℝ, 0 < Dq C r := by
    intro r
    unfold Dq
    nlinarith [sq_nonneg (2 * C * r - 1)]
  let F : ℝ → ℝ := fun r => 1 / w * arctan ((2 * C * r - 1) / (2 * w))
  have hF : ∀ r : ℝ, HasDerivAt F (1 / Dq C r) r := by
    intro r
    have h0 : HasDerivAt (fun r : ℝ => (2 * C * r - 1) / (2 * w)) (2 * C / (2 * w)) r := by
      have := ((hasDerivAt_id r).const_mul (2 * C)).sub_const 1
      simpa using this.div_const (2 * w)
    have h3 := (h0.arctan).const_mul (1 / w)
    refine h3.congr_deriv ?_
    have hDr := hD r
    unfold Dq at hDr ⊢
    field_simp
    rw [hw2]
    ring
  have hint : ∫ r in (0 : ℝ)..yE C, 1 / Dq C r = F (yE C) - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hF r)
      (by
        apply Continuous.intervalIntegrable
        exact continuous_const.div (by unfold Dq; fun_prop) (fun r => (hD r).ne'))
  have hyE : 2 * C * yE C - 1 = (1 - 3 * C) / (1 - C) := by
    unfold yE
    have : (1 : ℝ) - C ≠ 0 := by linarith
    field_simp
    ring
  unfold Ical ICrun IArctan
  rw [hint]
  simp only [F, hyE]
  rw [← hw]
  have e0 : (2 * C * 0 - 1) / (2 * w) = -(1 / (2 * w)) := by ring
  rw [e0, Real.arctan_neg]
  have : (1 - 3 * C) / (1 - C) / (2 * w) = (1 - 3 * C) / (2 * (1 - C) * w) := by
    rw [div_div]; ring
  rw [this]
  ring

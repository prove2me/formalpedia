-- Prove2me | Theorems.hex_16.hex_fa.Thm_RefractedLevy2010_Bridges_monotoneFeedbackLevelAvoidance
-- name    : RefractedLevy2010.Bridges.monotoneFeedbackLevelAvoidance
-- status  : Open
-- author  : @WillR
-- created : 2026-12-13T11:06:41.656704+00:00
-- url     : https://prove2.me/theorems/16fa174b-ac51-50b3-bf9c-2544ab3c3867
-- title:
--   A driver that cannot occupy a level under a bounded correction admits hard threshold feedback
-- statement:
--   Ordered smooth feedback produces a monotone limit, and the a priori avoidance of the threshold makes the discontinuous feedback integral converge.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem RefractedLevy2010.Bridges.monotoneFeedbackLevelAvoidance (F : ℝ → ℝ) (hFm : Measurable F) (δ b : ℝ) (hδ : 0 ≤ δ)
    (hNo : ∀ C : ℝ → ℝ, Measurable C →
      (∀ t s : ℝ, 0 ≤ t → t ≤ s → 0 ≤ C s-C t ∧ C s-C t ≤ δ*(s-t)) →
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), F t-C t ≠ b)
    (V r : ℕ → ℝ → ℝ) (hVm : ∀ n, Measurable (V n)) (hrm : ∀ n, Measurable (r n))
    (hrx : ∀ n, Monotone (r n)) (hrn : ∀ z, Monotone (fun n => r n z))
    (hR : ∀ n z, 0 ≤ r n z ∧ r n z ≤ 1)
    (hrlim : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)))
    (heq : ∀ n t, 0 ≤ t → V n t = F t - δ * ∫ s in (0 : ℝ)..t, r n (V n s)) :
    ∃ U : ℝ → ℝ, Measurable U ∧ (∀ t ≥ 0, Tendsto (fun n => V n t) atTop (𝓝 (U t))) ∧
      (∀ t ≥ 0, U t = F t - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0)  := by sorry

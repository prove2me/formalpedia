-- Prove2me | Theorems.hex_36.hex_65.Thm_RefractedLevy2010_Bridges_feedbackLimitHardRate
-- name    : RefractedLevy2010.Bridges.feedbackLimitHardRate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:18:09.747631+00:00
-- url     : https://prove2.me/theorems/366548b2-3a9e-565c-923d-f1a7c1536eaf
-- title:
--   Zero threshold occupation identifies the limiting strict feedback rate
-- statement:
--   Pass the ordered Lipschitz approximations through the time integral by dominated convergence once the limiting path does not occupy the threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem RefractedLevy2010.Bridges.feedbackLimitHardRate (F U : ℝ → ℝ) (δ b : ℝ)
    (V r : ℕ → ℝ → ℝ) (hVm : ∀ n, Measurable (V n)) (hrm : ∀ n, Measurable (r n))
    (hrx : ∀ n, Monotone (r n)) (hR : ∀ n z, 0 ≤ r n z ∧ r n z ≤ 1)
    (hrlim : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)))
    (heq : ∀ n t, 0 ≤ t → V n t = F t - δ * ∫ s in (0 : ℝ)..t, r n (V n s))
    (hU : ∀ t ≥ 0, Tendsto (fun n => V n t) atTop (𝓝 (U t)))
    (hn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t ≠ b) :
    ∀ t ≥ 0, U t = F t - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0  := by sorry

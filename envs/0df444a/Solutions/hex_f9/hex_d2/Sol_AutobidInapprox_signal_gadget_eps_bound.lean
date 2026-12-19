-- Prove2me | solution 1 for AutobidInapprox.signal_gadget_eps_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:12:14.521831+00:00
-- url     : https://prove2.me/submissions/fca181c7-79ca-4ab5-9129-afe508784f64

import Mathlib

theorem solution (γ ε : ℝ) (hγ1 : γ < 1) (hε0 : 0 < ε)
    (hε : ε < (1 - γ) / 4) :
    1 + γ + 2 * ε * γ + 3 * ε < 2 + 2 * ε ∧
    1 / 2 + γ * (1 / 2 + ε) + 1 + 3 * ε < 2 + 2 * ε ∧
    γ * (1 + ε) + 1 + 2 * ε < 2 + ε := by
  have hεγ : ε * γ ≤ ε := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

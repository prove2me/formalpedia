-- Prove2me | Theorems.hex_10.hex_22.Thm_Noba2021_Bridges_exitAEContinuityFromMonotone
-- name    : Noba2021.Bridges.exitAEContinuityFromMonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:15:05.116744+00:00
-- url     : https://prove2.me/theorems/10220f63-07d6-51e3-aca8-33f20e0f7435
-- title:
--   Almost-everywhere continuity of monotone exit transforms
-- statement:
--   Monotone and antitone real transformed payoffs have countably many discontinuities and are continuous almost everywhere for Lebesgue measure on the interval.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.exitAEContinuityFromMonotone (u d : ℝ → ℝ) (a : ℝ)
    (hu : Monotone u) (hd : Antitone d) :
    ∀ᵐ x ∂volume.restrict (Icc 0 a),
      ContinuousWithinAt u (Icc 0 a) x ∧ ContinuousWithinAt d (Icc 0 a) x := by sorry

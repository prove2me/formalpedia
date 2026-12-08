-- Prove2me | Theorems.hex_1b.hex_7f.Thm_Noba2018_Periodic_Bridges_oneLipschitzGapFromDerivative
-- name    : Noba2018.Periodic.Bridges.oneLipschitzGapFromDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:49:56.143776+00:00
-- url     : https://prove2.me/theorems/1b7f6f9e-9c1b-5750-acee-0edd0b36988e
-- title:
--   One Lipschitz Gap From Derivative
-- statement:
--   Assemble the exact high-rate limit on the actual periodically observed reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
open Set
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.oneLipschitzGapFromDerivative (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ Ioo a b, 0 ≤ deriv f x ∧ deriv f x ≤ 1) :
    |f b-f a| ≤ b-a := by sorry

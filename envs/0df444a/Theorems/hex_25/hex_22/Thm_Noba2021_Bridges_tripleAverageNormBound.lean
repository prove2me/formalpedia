-- Prove2me | Theorems.hex_25.hex_22.Thm_Noba2021_Bridges_tripleAverageNormBound
-- name    : Noba2021.Bridges.tripleAverageNormBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:20:21.860566+00:00
-- url     : https://prove2.me/theorems/2522e0a5-91ff-50d4-8540-a5a3c2caa65d
-- title:
--   One-variable local oscillation bound for three successive averages
-- statement:
--   Each positive averaged shift remains in the same centered interval, reducing its worst approximation error to the mean oscillation there.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.tripleAverageNormBound (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    let A (g : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, g (y+s))/ε
    |A (A (A f)) x-f x|≤(∫ y in Icc (x-7*ε) (x+7*ε), |f y-f x|)/ε := by sorry

-- Prove2me | Theorems.hex_0d.hex_71.Thm_RefractedLevy2010_Bridges_antitoneIncrementsLipschitz
-- name    : RefractedLevy2010.Bridges.antitoneIncrementsLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:05:06.004168+00:00
-- url     : https://prove2.me/theorems/0d71cee4-cdf6-5ea5-b0be-1cd137339e4e
-- title:
--   A monotone function with decreasing increments is locally Lipschitz inside the half-line
-- statement:
--   Telescope equal-length increments to bound each interior secant by the total increase divided by its distance from the left endpoint.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set MeasureTheory

theorem RefractedLevy2010.Bridges.antitoneIncrementsLipschitz (g : ℝ → ℝ) (hmon : MonotoneOn g (Ici (0 : ℝ)))
    (hdec : ∀ x y h : ℝ, 0 ≤ x → x ≤ y → 0 ≤ h → g (y+h)-g y ≤ g (x+h)-g x)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |g x-g y| ≤ (2*(g b-g 0)/a) * |x-y|  := by sorry

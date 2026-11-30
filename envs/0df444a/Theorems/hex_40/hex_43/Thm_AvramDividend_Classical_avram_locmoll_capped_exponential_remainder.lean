-- Prove2me | Theorems.hex_40.hex_43.Thm_AvramDividend_Classical_avram_locmoll_capped_exponential_remainder
-- name    : AvramDividend.Classical.avram_locmoll_capped_exponential_remainder
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:08:16.527248+00:00
-- url     : https://prove2.me/theorems/404387e9-731b-5905-9a93-f4c1d0a1e741
-- title:
--   Uniform continuous quadratic remainder for capped smooth tests in exponential coordinates
-- statement:
--   On a compact reserve band, express the capped smooth test as its constant and linear exponential terms plus a quadratic exponential remainder. Extend the quotient continuously at one using the second derivative, and at zero using vanishing on the negative half-line. The quotient is bounded and has a uniform spatial modulus, including the tail at infinity.
-- source:
--   Analytic remainder for Avram Proposition 4(i), uniform capped transition generator 6713655c-edd0-5200-8624-20f536fafab4.

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Exponential
open Set Filter
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_capped_exponential_remainder
    (δ R : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0) :
    ∃ (H : ℝ → ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ y ∈ Icc δ R, Continuous (H y)) ∧
      (∀ y ∈ Icc δ R, ∀ z ≥ 0, |H y z| ≤ M) ∧
      (∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ y ∈ Icc δ R,
        ∀ x ∈ Icc δ R, dist y x < d →
          ∀ z ≥ 0, |H y z - H x z| ≤ ε) ∧
      (∀ y ∈ Icc δ R, H y 1 = (iteratedDeriv 2 g y - deriv g y)/2) ∧
      (∀ y ∈ Icc δ R, ∀ v : ℝ,
        g (min (y+v) (R+1)) = g y + deriv g y * (Real.exp v-1) +
          (Real.exp v-1)^2 * H y (Real.exp v)) := by sorry

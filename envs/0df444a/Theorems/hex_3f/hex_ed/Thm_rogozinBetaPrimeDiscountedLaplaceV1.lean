-- Prove2me | Theorems.hex_3f.hex_ed.Thm_rogozinBetaPrimeDiscountedLaplaceV1
-- name    : rogozinBetaPrimeDiscountedLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:05:19.75634+00:00
-- url     : https://prove2.me/theorems/3fed0b34-2212-554e-88a9-8cc30bfc12dc
-- title:
--   Beta-prime stable overshoot Laplace transform
-- statement:
--   For beta-prime passage parameters 0 < p < 1 and positive starting gap and Laplace rate, evaluate the Laplace transform of the finite overshoot density. Tonelli replaces the Cauchy kernel by its exponential tail; Gamma and reflection identities then recover the weighted stable ladder potential tail.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Theorems.hex_f0.hex_29.Thm_Kyprianou_Ch05_positiveDilationSetLIntegralV1
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem rogozinBetaPrimeDiscountedLaplaceV1 (p a b : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal
      ((Real.sin (Real.pi*p)/Real.pi) * a^p * t^(-p)/(a+t) * Real.exp (-b*(a+t)))) =
      ENNReal.ofReal (b^p / Real.Gamma p) *
      (∫⁻ y in Ioi a, ENNReal.ofReal (y^(p-1)*Real.exp (-b*y))) := by sorry

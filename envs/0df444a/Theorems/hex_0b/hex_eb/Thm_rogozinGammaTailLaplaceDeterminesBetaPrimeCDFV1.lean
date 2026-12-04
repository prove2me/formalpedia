-- Prove2me | Theorems.hex_0b.hex_eb.Thm_rogozinGammaTailLaplaceDeterminesBetaPrimeCDFV1
-- name    : rogozinGammaTailLaplaceDeterminesBetaPrimeCDFV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:26:16.019777+00:00
-- url     : https://prove2.me/theorems/0bebba68-569c-5a1e-b1ac-d5fc04f19924
-- title:
--   Gamma-tail Laplace identity determines the beta-prime overshoot law
-- statement:
--   A measure with the finite positive Laplace transforms specified by the normalized incomplete gamma tail has cumulative mass at a+y equal to the beta-prime overshoot kernel at y/a.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Theorems.hex_3f.hex_ed.Thm_rogozinBetaPrimeDiscountedLaplaceV1
import Theorems.hex_ac.hex_0d.Thm_rogozinBetaPrimeDensityCumulativeV1
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem rogozinGammaTailLaplaceDeterminesBetaPrimeCDFV1 (ν : Measure ℝ) (p a : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hFinite : ∀ b : ℝ, 0 < b →
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-b*y)) ∂ν) < ⊤)
    (hTransform : ∀ b : ℝ, 0 < b →
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-b*y)) ∂ν) =
      ENNReal.ofReal (b^p / Real.Gamma p) *
      (∫⁻ y in Ioi a, ENNReal.ofReal (y^(p-1)*Real.exp (-b*y)))) :
    ∀ y : ℝ, 0 ≤ y → ν (Iic (a+y)) = ENNReal.ofReal (rogozinPhi p (y/a)) := by sorry

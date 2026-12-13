-- Prove2me | Theorems.hex_2d.hex_4f.Thm_KLP2012_Bridges_erlangCoefficientBounds
-- name    : KLP2012.Bridges.erlangCoefficientBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:30:07.667695+00:00
-- url     : https://prove2.me/theorems/2d4f8d70-1eef-5dd4-b0ab-ba14a545d101
-- title:
--   Rational interval enclosures of the curvature and shifted slope coefficients
-- statement:
--   Enclose every positive factor from the isolated cubic roots, then combine products and quotients with exact arithmetic.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.erlangCoefficientBounds (a b p α β φ : ℝ)
    (ha : a ∈ Icc ((-18674771/12500000:ℝ) : ℝ) (-74699083/50000000:ℝ))
    (hb : b ∈ Icc ((-6625987/100000000:ℝ) : ℝ) (-1325197/20000000:ℝ))
    (hp : p ∈ Icc ((4887239/100000000:ℝ) : ℝ) (4887241/100000000:ℝ))
    (hα : α ∈ Icc ((-24841213/12500000:ℝ) : ℝ) (-99364851/50000000:ℝ))
    (hβ : β ∈ Icc ((-99649/20000000:ℝ) : ℝ) (-498243/100000000:ℝ))
    (hφ : φ ∈ Icc ((6312113973/50000000:ℝ) : ℝ) (12624227949/100000000:ℝ))
    :
    ((1+a)^2*a^2/((2067/100:ℝ)*(b-a)*(p-a))) ∈ Icc 0.0119619 0.0119621 ∧
    ((1+b)^2*b^2/((2067/100:ℝ)*(b-a)*(p-b))) ≤ (0.0011267:ℝ) ∧
    ((1+p)^2*p^2/((2067/100:ℝ)*(p-a)*(p-b))) ∈ Icc 0.0007156 0.0007158 ∧
    (2059/100:ℝ)*(1+α)^2/((8/100:ℝ)*(β-α)*φ) ∈ Icc 0 1.00251 ∧
    (1.01823:ℝ) ≤ (2059/100:ℝ)*(1+β)^2/((8/100:ℝ)*(β-α)*φ)  := by sorry

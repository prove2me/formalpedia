-- Prove2me | Theorems.hex_36.hex_ff.Thm_Noba2021_Bridges_distinctContactWithoutMeasurablePath
-- name    : Noba2021.Bridges.distinctContactWithoutMeasurablePath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:19:18.602248+00:00
-- url     : https://prove2.me/theorems/36ffcd16-48c5-5305-9027-01e721ec4529
-- title:
--   Distinct regulator support using a measurable null cover
-- statement:
--   At positive barrier width the post-jump contact measures are mutually singular, using a measurable null cover without requiring separate measurability of the reserve path.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem Noba2021.Bridges.distinctContactWithoutMeasurablePath (μ ν : Measure ℝ) (y : ℝ → ℝ) (a : ℝ)
    (ha : 0 < a) (hband : ∀ t, y t ∈ Icc 0 a)
    (hμneg : μ (Iio 0) = 0) (hνneg : ν (Iio 0) = 0)
    (hμ : μ {t | y t < a} = 0) (hν : ν {t | 0 < y t} = 0) :
    μ {t | 0 ≤ t ∧ y t = a}ᶜ = 0 ∧ ν {t | 0 ≤ t ∧ y t = 0}ᶜ = 0 ∧ μ ⟂ₘ ν := by sorry

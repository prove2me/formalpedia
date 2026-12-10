-- Prove2me | Theorems.hex_21.hex_b4.Thm_Mata2024_Bridges_cumulativeCountRealSandwich
-- name    : Mata2024.Bridges.cumulativeCountRealSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:42:54.183186+00:00
-- url     : https://prove2.me/theorems/21b4af12-45fe-5917-bda1-1c6fa69f7fb1
-- title:
--   cumulativeCountRealSandwich
-- statement:
--   Convert the almost-sure ENNReal regulator-count inequalities to real inequalities.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.cumulativeCountRealSandwich {A : Type} [MeasurableSpace A] (μ : Measure A)
    (U V X Y : A → ℝ≥0∞) (L R : A → ℝ)
    (hU : ∀ᵐ a ∂μ,U a ≠ ⊤) (hV : ∀ᵐ a ∂μ,V a ≠ ⊤)
   
    (h : ∀ᵐ a ∂μ, 0≤L a ∧ 0≤R a ∧
      X a≤ENNReal.ofReal (L a) ∧ ENNReal.ofReal (L a)≤U a ∧
      Y a≤ENNReal.ofReal (R a) ∧ ENNReal.ofReal (R a)≤V a) :
    ∀ᵐ a ∂μ, (X a).toReal≤L a ∧ L a≤(U a).toReal ∧
      (Y a).toReal≤R a ∧ R a≤(V a).toReal := by sorry

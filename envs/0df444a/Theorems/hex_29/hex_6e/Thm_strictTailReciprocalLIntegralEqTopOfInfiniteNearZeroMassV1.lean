-- Prove2me | Theorems.hex_29.hex_6e.Thm_strictTailReciprocalLIntegralEqTopOfInfiniteNearZeroMassV1
-- name    : strictTailReciprocalLIntegralEqTopOfInfiniteNearZeroMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:55:19.325602+00:00
-- url     : https://prove2.me/theorems/296ef9b8-5619-5908-89c4-066b35875232
-- title:
--   A reciprocal strict tail has infinite mass near zero
-- statement:
--   Let a measure have infinite mass on (0,b] but finite mass on each strict upper tail (t,b] with t positive. On every positive interval (0,r], the extended nonnegative integral of the reciprocal strict upper-tail mass against the original measure is infinite. The upper tail excludes the point t; atoms are allowed.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.11; deterministic support for finite-jump compression

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false

theorem strictTailReciprocalLIntegralEqTopOfInfiniteNearZeroMassV1
    (rho : Measure ℝ) (b : ℝ) (hb : 0 < b)
    (hInfinite : rho (Ioc 0 b) = ⊤)
    (hFinite : ∀ t : ℝ, 0 < t → rho (Ioc t b) ≠ ⊤) (r : ℝ) (hr : 0 < r) :
    (∫⁻ t in Ioc 0 r, (rho (Ioc t b))⁻¹ ∂rho) = ⊤ := by sorry

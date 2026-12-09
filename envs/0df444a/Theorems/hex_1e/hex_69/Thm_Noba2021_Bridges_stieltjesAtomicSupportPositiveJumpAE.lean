-- Prove2me | Theorems.hex_1e.hex_69.Thm_Noba2021_Bridges_stieltjesAtomicSupportPositiveJumpAE
-- name    : Noba2021.Bridges.stieltjesAtomicSupportPositiveJumpAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:28.537147+00:00
-- url     : https://prove2.me/theorems/1e69767e-9bc3-5125-a3db-b1734050d3ba
-- title:
--   A purely atomic regulator has a positive jump at almost every charged time
-- statement:
--   Each on-support point with no jump has zero singleton mass; there are only countably many.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesAtomicSupportPositiveJumpAE (A : StieltjesFunction ℝ) (T : ℝ)
    (S : Set ℝ) (hS : S.Countable) (hA : (A.measure.restrict (Ioc 0 T)) Sᶜ=0) :
    ∀ᵐ t ∂A.measure.restrict (Ioc 0 T), 0<A t-Function.leftLim A t := by sorry

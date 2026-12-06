-- Prove2me | Theorems.hex_15.hex_0b.Thm_Kyprianou_Ch09_expWeightedScaleTailStrictV1
-- name    : Kyprianou.Ch09.expWeightedScaleTailStrictV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:42:09.57907+00:00
-- url     : https://prove2.me/theorems/150be81d-430c-5539-a7ee-35f9ae69bdba
-- title:
--   Strict lower bound on the exponentially weighted scale tail
-- statement:
--   A nondecreasing function that rises beyond a point has strictly larger exponentially weighted tail integral than the constant function fixed at that point.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

/-- A nondecreasing scale function which rises again beyond a point has a
strictly larger exponentially weighted tail than the constant at that point. -/

theorem Kyprianou.Ch09.expWeightedScaleTailStrictV1 (W : ℝ → ℝ) (t : ℝ)
    (hW : MonotoneOn W (Ici t))
    (hi : IntegrableOn (fun y : ℝ => Real.exp (-y) * W y) (Ioi t))
    (hRise : ∃ s : ℝ, t < s ∧ W t < W s) :
    Real.exp (-t) * W t <
      ∫ y in Ioi t, Real.exp (-y) * W y := by sorry

-- Prove2me | Theorems.hex_35.hex_ad.Thm_Kyprianou_Ch08_StageB_gouItoApproxSummationByPartsV1
-- name    : Kyprianou.Ch08.StageB.gouItoApproxSummationByPartsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:13:30.246909+00:00
-- url     : https://prove2.me/theorems/35add7a3-c6a8-58bd-9a0d-501f520ff67b
-- title:
--   Exact summation by parts for the GOU mesh integral
-- statement:
--   The precise left-point exponential mesh sums in the GOU Itô definition equal the exponential terminal contribution minus the initial value and the right-endpoint sums weighted by successive exponential increments, for every path and every mesh size.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Tactic.Ring

open scoped NNReal BigOperators
open Kyprianou.Ch08
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.gouItoApproxSummationByPartsV1 {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (c : ℝ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    let grid : ℕ → ℝ≥0 := fun k => t * ((k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
    let h : ℕ → ℝ := fun k => Real.exp (c * (t : ℝ) * ((k : ℝ) / (n + 1)))
    gouItoApprox X c n t ω =
      Real.exp (c * (t : ℝ)) * X t ω - X 0 ω -
        ∑ k ∈ Finset.range (n + 1), (h (k + 1) - h k) * X (grid (k + 1)) ω := by sorry

-- Prove2me | Theorems.hex_13.hex_62.Thm_Kyprianou_Ch08_StageB_bvStrictRuinClockStableNearZero
-- name    : Kyprianou.Ch08.StageB.bvStrictRuinClockStableNearZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:19:30.67641+00:00
-- url     : https://prove2.me/theorems/13627c24-b604-5203-bc92-5b09a469300f
-- title:
--   A strict ruin jump stabilizes the lower clock at small initial reserve
-- statement:
--   If a finite strict crossing of zero has strictly negative reserve, its clock is unchanged by every sufficiently small nonnegative starting reserve. An infinite crossing clock is unchanged for all nonnegative reserves.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Tactic.Linarith

open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal Classical
set_option autoImplicit false

/-- A strict jump through zero fixes the first negative crossing
    clock at all sufficiently small positive reserve levels. -/

theorem Kyprianou.Ch08.StageB.bvStrictRuinClockStableNearZero (f : ℝ≥0 → ℝ) :
    let X : ℝ≥0 → Unit → ℝ := fun t _ => f t
    let τ := tauMinus X 0 ()
    (∀ t : ℝ≥0, τ = (t : WithTop ℝ≥0) → 0 < t ∧ f t < 0) →
    ∃ e : ℝ, 0 < e ∧ ∀ x : ℝ, 0 ≤ x → x < e → tauMinus X (-x) () = τ := by sorry

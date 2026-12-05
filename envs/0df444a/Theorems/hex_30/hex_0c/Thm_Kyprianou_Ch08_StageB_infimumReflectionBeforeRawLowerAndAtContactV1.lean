-- Prove2me | Theorems.hex_30.hex_0c.Thm_Kyprianou_Ch08_StageB_infimumReflectionBeforeRawLowerAndAtContactV1
-- name    : Kyprianou.Ch08.StageB.infimumReflectionBeforeRawLowerAndAtContactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:55.258133+00:00
-- url     : https://prove2.me/theorems/300c9f03-ebd2-5eb8-93fd-a0f773a76291
-- title:
--   Infimum reflection before raw lower passage and at its contact
-- statement:
--   Before the raw lower first passage from a nonnegative initial level, reflection makes no adjustment. If that first passage is finite, the reflected height at its contact is zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_4a.hex_da.Thm_Kyprianou_Ch08_StageB_strictUpperClockWeakContactOfRightContinuityV1
import Mathlib.Tactic.Linarith

open Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.infimumReflectionBeforeRawLowerAndAtContactV1 (f : ℝ≥0 → ℝ) (x : ℝ) (hx : 0 ≤ x) (h0 : f 0 = 0)
    (hRc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) :
    let X : ℝ≥0 → Unit → ℝ := fun s _ => f s
    let v := tauMinus (fun s (_ : Unit) => x+f s) 0 ()
    (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < v → reflectAtInf X x t () = x+f t) ∧
    (∀ r : ℝ≥0, v = (r : WithTop ℝ≥0) → reflectAtInf X x r () = 0) := by sorry

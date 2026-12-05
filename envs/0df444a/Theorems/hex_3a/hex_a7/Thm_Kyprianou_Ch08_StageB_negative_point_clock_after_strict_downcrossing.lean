-- Prove2me | Theorems.hex_3a.hex_a7.Thm_Kyprianou_Ch08_StageB_negative_point_clock_after_strict_downcrossing
-- name    : Kyprianou.Ch08.StageB.negative_point_clock_after_strict_downcrossing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:33:45.399269+00:00
-- url     : https://prove2.me/theorems/3aa7e2ff-5dfe-5de7-b8b9-f183e4f6dd9b
-- title:
--   Point clock equals the restarted strict upward clock
-- statement:
--   After a strictly positive time at a nonpositive reserve, the first actual zero visit equals the restart time plus the strict upward passage clock of the future increments. This includes zero deficit and only requires an upward germ at the first actual point visit, and no zero visit before the restart.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_d8.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_up_contact_from_below
import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter MeasureTheory Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- Starting after a strictly positive time when the reserve is nonpositive,
    the first exact point visit is the restart time plus the strict upper
    clock. Only an upward germ at the first actual point visit is required;
    a zero deficit at the restart is explicitly allowed. -/

theorem Kyprianou.Ch08.StageB.negative_point_clock_after_strict_downcrossing (f ell : ℝ≥0 → ℝ) (r : ℝ≥0) (hr0 : 0 < r) (hr : f r ≤ 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (hPrior : ∀ t : ℝ≥0, 0 < t → f t = 0 → r ≤ t) :
    let T := hitNegative (fun t (_ : Unit) => f t) 0 ()
    (∀ a : ℝ≥0, T = (a : WithTop ℝ≥0) → ∀ e : ℝ≥0, 0 < e →
      ∃ t : ℝ≥0, 0 < t ∧ t < e ∧ 0 < f (a+t)) →
    T = (r : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => f (r+t) - f r) (-f r) () := by sorry

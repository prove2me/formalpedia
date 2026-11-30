-- Prove2me | Theorems.hex_1b.hex_67.Thm_Kyprianou_Ch05_pairGridLawEqOfIncrementLawV1
-- name    : Kyprianou.Ch05.pairGridLawEqOfIncrementLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:01:02.387203+00:00
-- url     : https://prove2.me/theorems/1b677ac2-4c59-514a-ac51-00f350728cf1
-- title:
--   pairGridLawEqOfIncrementLawV1
-- statement:
--   Cumulative grid values are measurable sums of independent increment vectors.
-- source:
--   Kyprianou (2006), Exercise 5.4, joint Levy process path-law identification.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.pairGridLawEqOfIncrementLawV1
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    (X : NNReal → Omega → ℝ × ℝ) (Y : NNReal → Lambda → ℝ × ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hY : ∀ t, AEMeasurable (Y t) Q)
    (hzX : X 0 = fun _ => 0) (hzY : Y 0 = fun _ => 0)
    (t : ℕ → NNReal) (n : ℕ) (ht0 : t 0 = 0)
    (hInc : P.map (fun w => fun i : Fin n => X (t (i.val+1)) w - X (t i.val) w) =
      Q.map (fun w => fun i : Fin n => Y (t (i.val+1)) w - Y (t i.val) w)) :
    P.map (fun w => fun i : Fin n => X (t (i.val+1)) w) =
      Q.map (fun w => fun i : Fin n => Y (t (i.val+1)) w) := by sorry

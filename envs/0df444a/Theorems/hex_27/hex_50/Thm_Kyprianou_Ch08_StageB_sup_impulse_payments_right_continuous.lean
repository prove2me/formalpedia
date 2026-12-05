-- Prove2me | Theorems.hex_27.hex_50.Thm_Kyprianou_Ch08_StageB_sup_impulse_payments_right_continuous
-- name    : Kyprianou.Ch08.StageB.sup_impulse_payments_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:58:53.542425+00:00
-- url     : https://prove2.me/theorems/2750b335-5e61-5c9f-8c0c-4bd421161994
-- title:
--   Strict-record impulse payments are right-continuous on locally bounded paths
-- statement:
--   For a fixed positive impulse size, only finitely many record levels can have been paid in any bounded time interval. Since payments include the upper passage clock itself, aggregate payments are right-continuous.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal Topology

theorem Kyprianou.Ch08.StageB.sup_impulse_payments_right_continuous {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (x d : ℝ)
    (hd : 0 < d)
    (hrc : ∀ s : ℝ≥0, ContinuousWithinAt (fun r => X r ω) (Ici s) s)
    (hbdd : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω})
    (t : ℝ≥0) :
    ContinuousWithinAt (fun s => supImpulsePayments X x d s ω) (Ici t) t := by sorry

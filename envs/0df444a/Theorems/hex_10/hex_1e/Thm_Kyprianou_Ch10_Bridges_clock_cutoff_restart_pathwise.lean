-- Prove2me | Theorems.hex_10.hex_1e.Thm_Kyprianou_Ch10_Bridges_clock_cutoff_restart_pathwise
-- name    : Kyprianou.Ch10.Bridges.clock_cutoff_restart_pathwise
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:36:46.327568+00:00
-- url     : https://prove2.me/theorems/101e0b84-39bd-5c51-b219-a345cb6cf5b2
-- title:
--   The finite observation cutoff factors pathwise through reflected future passage
-- statement:
--   On a clean pre-observation history with nonnegative state, use additive passage and exponential factors on the reflected future increments. Prior negative contact or a negative current state makes the cutoff contribution vanish.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.clock_cutoff_restart_pathwise {Ω : Type} (X : Time → Ω → ℝ) (w : Ω)
    (hX : ∀ s : Time, ContinuousWithinAt (fun r => X r w) (Ici s) s)
    (t q : Time) :
    letI := Classical.propDecidable
    let v := fun r => X t w - X (t+r) w
    let R := sInf ((fun a : ℚ => (Real.toNNReal (a : ℝ) : Mass)) ''
      {a : ℚ | X t w < v (Real.toNNReal (a : ℝ))})
    expNegMass q (t : Mass) - expNegMass q (Levy.firstStrictNegative X w) =
      if (∀ s : Time, s < t → 0 ≤ X s w) ∧ 0 ≤ X t w then
        expNegMass q (t : Mass) * (1 - expNegMass q R)
      else 0 := by sorry

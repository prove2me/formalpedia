-- Prove2me | Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch08_StageB_supImpulseDyadicPathConvergenceV1
-- name    : Kyprianou.Ch08.StageB.supImpulseDyadicPathConvergenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:01:24.69485+00:00
-- url     : https://prove2.me/theorems/43b375be-bcfa-5298-bf9e-a570f62607a4
-- title:
--   Dyadic reflected reserve and strict killing clocks decrease to their exact paths
-- statement:
--   For every dyadic tail, the delayed impulse reserve and its strict ruin clock converge monotonically down to the genuine reflected reserve and strict exit clock.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_7b.hex_e4.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_bounds_actual_reflection
import Theorems.hex_10.hex_09.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_tendsto_of_uniform_lag
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.supImpulseDyadicPathConvergenceV1 {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (x a : ℝ) (hx : 0 ≤ x) (N : ℕ) (h0 : X 0 w = 0)
    (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hb : ∀ t : ℝ≥0, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w}) :
    let e := fun n : ℕ => supImpulseSpacing (n+N)
    let U := fun t : ℝ≥0 => a - reflectAtSup X x t w
    let V := fun n (t : ℝ≥0) => supImpulseReserve X x a (e n) t w
    let τ := reflectedSupExit X x a w
    let τn := fun n => supImpulseRuin X x a (e n) w
    (Antitone τn ∧ (∀ n, τ ≤ τn n) ∧ Tendsto τn atTop (𝓝 τ)) ∧
    ∀ t, Antitone (fun n => V n t) ∧ (∀ n, U t ≤ V n t) ∧
      Tendsto (fun n => V n t) atTop (𝓝 (U t)) := by sorry

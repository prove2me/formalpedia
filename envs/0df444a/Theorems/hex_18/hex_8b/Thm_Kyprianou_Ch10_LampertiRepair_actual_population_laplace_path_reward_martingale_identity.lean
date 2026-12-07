-- Prove2me | Theorems.hex_18.hex_8b.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_laplace_path_reward_martingale_identity
-- name    : Kyprianou.Ch10.LampertiRepair.actual_population_laplace_path_reward_martingale_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:27:16.648802+00:00
-- url     : https://prove2.me/theorems/188b4598-ec0b-5e65-9b0f-fa7e6eebb3c8
-- title:
--   The actual population Laplace generator integrates along original paths
-- statement:
--   Use the actual integrated generator tested against the original natural history, then exchange the bounded generator integral with expectation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.actual_population_laplace_path_reward_martingale_identity
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hLap : ∀ (x t q : Time), laplace Y x t q =
      expNegMass (u (t:ℝ) q).toNNReal (x : Mass))
    (x q : Time) (hq : 0 < q) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y a.toNNReal] A)
    (H : ℝ × Ω → Mass) (hH : Measurable H)
    (hVersion : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w) :
    (∫ w in A, (expNegMass q (Y.process b.toNNReal w)).toReal ∂Y.law x) -
      (∫ w in A, (expNegMass q (Y.process a.toNNReal w)).toReal ∂Y.law x) =
    ∫ w in A, (∫ t in a..b, Mechanism.psi T q *
      ((H (t,w)).toReal * Real.exp (-((q : ℝ) * (H (t,w)).toReal)))) ∂Y.law x := by sorry

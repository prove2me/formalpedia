-- Prove2me | Theorems.hex_2c.hex_9d.Thm_Kyprianou_Ch10_LampertiRepair_actual_branching_restricted_laplace_real
-- name    : Kyprianou.Ch10.LampertiRepair.actual_branching_restricted_laplace_real
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:21:34.773503+00:00
-- url     : https://prove2.me/theorems/2c9df4b3-9706-5ec9-9e7f-6ddbfe0e98f3
-- title:
--   The actual history preserves the real Laplace conditional expectation
-- statement:
--   Convert the exact original path Markov Laplace identity to real expectations, since the nonnegative tests are bounded.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_branching_restricted_laplace_real
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q =
      expNegMass (u (t:ℝ) q).toNNReal (x : Mass))
    (x s t q : Time) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y s] A) :
    (∫ w in A, (expNegMass q (Y.process (s+t) w)).toReal ∂Y.law x) =
      ∫ w in A, (expNegMass (u (t:ℝ) q).toNNReal (Y.process s w)).toReal ∂Y.law x := by sorry

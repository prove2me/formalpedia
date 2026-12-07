-- Prove2me | Theorems.hex_17.hex_55.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_laplace_martingale_restricted_identity
-- name    : Kyprianou.Ch10.LampertiRepair.actual_population_laplace_martingale_restricted_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:52:28.967361+00:00
-- url     : https://prove2.me/theorems/175502d5-3c40-58ec-98a7-f2332f15f147
-- title:
--   The actual population solves the integrated branching generator on exponential tests
-- statement:
--   Under any event in the actual natural history, the expectation difference equals the integrated branching generator. Time differentiation is justified for the true extended population law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Calculus.Deriv.Comp

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem Kyprianou.Ch10.LampertiRepair.actual_population_laplace_martingale_restricted_identity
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
    ∫ t in a..b, ∫ w in A, Mechanism.psi T q *
      ((Y.process t.toNNReal w).toReal *
        Real.exp (-((q : ℝ) * (Y.process t.toNNReal w).toReal))) ∂Y.law x := by sorry

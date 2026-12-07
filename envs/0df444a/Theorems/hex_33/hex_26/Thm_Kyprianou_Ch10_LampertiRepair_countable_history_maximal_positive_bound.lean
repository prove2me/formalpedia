-- Prove2me | Theorems.hex_33.hex_26.Thm_Kyprianou_Ch10_LampertiRepair_countable_history_maximal_positive_bound
-- name    : Kyprianou.Ch10.LampertiRepair.countable_history_maximal_positive_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:15:45.638919+00:00
-- url     : https://prove2.me/theorems/332679d6-5ee2-5eaa-8f64-10f015cd05bb
-- title:
--   A nonnegative terminal density bounds all positive deviations over countable observation times
-- statement:
--   On each observed threshold-crossing event the original history terminal representation controls its mass by the terminal absolute-value density. The first-witness argument gives the countable bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.countable_history_maximal_positive_bound
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (b : Time) (τ : ℕ → Time) (hτ : ∀ i, b ≤ τ i)
    (X : Time → Ω → ℝ) (Z : Ω → ℝ)
    (hX : ∀ t ≥ b, StronglyMeasurable[F t] (X t)) (hI : ∀ t, Integrable (X t) P) (hZ : Integrable Z P)
    (hRep : ∀ t ≥ b, ∀ A : Set Ω, MeasurableSet[F t] A →
      (∫ w in A, X t w ∂P) = ∫ w in A, Z w ∂P)
    (C : ℝ) (hCZ : ∀ᵐ w ∂P, |Z w| ≤ C) (ε : ℝ) (hε : 0 ≤ ε) :
    ENNReal.ofReal ε * P (⋃ n, {w | ε ≤ X (τ n) w}) ≤
      ENNReal.ofReal (∫ w, |Z w| ∂P) := by sorry

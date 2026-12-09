-- Prove2me | Theorems.hex_34.hex_3f.Thm_Renaud2019_Parisian_Bridges_m4PaymentInverseStieltjes
-- name    : Renaud2019.Parisian.Bridges.m4PaymentInverseStieltjes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:08:11.893087+00:00
-- url     : https://prove2.me/theorems/343f40f9-1c51-5acc-ac92-fa9dfa5ede92
-- title:
--   Right-continuous cumulative dividends invert their payment measure
-- statement:
--   Compare inverse pushforward masses on all lower intervals. The discrepancy at a single payment level has zero Lebesgue mass, including for cumulative jumps at time zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The nonnegative payment measure of a right-continuous cumulative
record is the pushforward of Lebesgue measure by its strict inverse.
In contrast to the continuous-record form, this includes all atoms,
including a payment at time zero. -/

theorem Renaud2019.Parisian.Bridges.m4PaymentInverseStieltjes (f : ℝ≥0 → ℝ) (hf : Monotone f)
    (hfc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (μ : Measure ℝ) (hμ0 : μ (Iio (0:ℝ)) = 0)
    (hμC : ∀ t : ℝ≥0, μ (Icc (0:ℝ) (t:ℝ)) = ENNReal.ofReal (f t)) :
    let A (y : ℝ) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : y < f t), (t : ℝ≥0∞)
    let B : Set ℝ := {y | 0 < y ∧ A y < ⊤}
    μ = (volume.restrict B).map (fun y => (A y).toReal) := by sorry

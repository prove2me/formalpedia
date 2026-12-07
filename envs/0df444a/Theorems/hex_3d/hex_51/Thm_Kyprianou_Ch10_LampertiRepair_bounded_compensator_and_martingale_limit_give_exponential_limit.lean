-- Prove2me | Theorems.hex_3d.hex_51.Thm_Kyprianou_Ch10_LampertiRepair_bounded_compensator_and_martingale_limit_give_exponential_limit
-- name    : Kyprianou.Ch10.LampertiRepair.bounded_compensator_and_martingale_limit_give_exponential_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:24:36.976545+00:00
-- url     : https://prove2.me/theorems/3d51b93b-2a0f-5822-a9ca-55578e9ae4ea
-- title:
--   A bounded positive compensator and a convergent compensated process give an exponential limit
-- statement:
--   The nonnegative primitive is increasing and bounded, hence it has a finite limit; add it back to the compensated process.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.bounded_compensator_and_martingale_limit_give_exponential_limit (L : ℝ≥0 → ℝ) (ψ C m : ℝ) (hL : ∀ t, 0 ≤ L t)
    (h : ∀ t : ℝ≥0,
      IntegrableOn (fun r : ℝ => L (Real.toNNReal r)) (Ioc (0 : ℝ) (t : ℝ)) ∧
        (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r)) ≤ C)
    (hM : Tendsto (fun t : ℝ≥0 => L t - ψ *
      (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r))) atTop (𝓝 m)) :
    ∃ l : ℝ, Tendsto L atTop (𝓝 l) := by sorry

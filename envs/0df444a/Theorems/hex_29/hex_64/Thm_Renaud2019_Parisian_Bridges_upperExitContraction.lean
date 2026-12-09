-- Prove2me | Theorems.hex_29.hex_64.Thm_Renaud2019_Parisian_Bridges_upperExitContraction
-- name    : Renaud2019.Parisian.Bridges.upperExitContraction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:58:42.791358+00:00
-- url     : https://prove2.me/theorems/2964ca58-dd5f-5600-85c1-8fbe996200f3
-- title:
--   Uniqueness for bounded upper-exit kernel equations
-- statement:
--   Iterate the kernel equation for the difference and use the uniform mass bound less than one.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem Renaud2019.Parisian.Bridges.upperExitContraction {E : Type*} [MeasurableSpace E]
    (S : Set E) (K : E → Measure E) (r : ℝ) (hr : 0 ≤ r) (hc : r < 1)
    (u v : E → ℝ)
    (hu : ∀ x ∈ S, Integrable u (K x)) (hv : ∀ x ∈ S, Integrable v (K x))
    (hcap : ∀ x ∈ S, (K x) Sᶜ = 0 ∧ (K x) univ < ⊤ ∧ (K x).real univ ≤ r)
    (hsize : ∀ x ∈ S, |u x-v x| ≤ 1)
    (heq : ∀ x ∈ S, u x-v x = ∫ y, (u y-v y) ∂K x) :
    ∀ x ∈ S, u x = v x := by sorry

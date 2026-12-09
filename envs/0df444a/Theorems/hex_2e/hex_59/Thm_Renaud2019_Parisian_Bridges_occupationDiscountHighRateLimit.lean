-- Prove2me | Theorems.hex_2e.hex_59.Thm_Renaud2019_Parisian_Bridges_occupationDiscountHighRateLimit
-- name    : Renaud2019.Parisian.Bridges.occupationDiscountHighRateLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:50:34.848073+00:00
-- url     : https://prove2.me/theorems/2e5925b1-3fa0-541c-90b8-efe3e27f3ad0
-- title:
--   Infinite occupation killing rate
-- statement:
--   If total un-killed discounted value is finite, increasing the exponential occupation killing rate retains exactly the payments at times with zero accumulated occupation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem Renaud2019.Parisian.Bridges.occupationDiscountHighRateLimit {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Ω → Measure T) (A B : Ω → T → ℝ)
    (hA : ∀ ω t, 0 ≤ A ω t)
    (hmA : ∀ ω, Measurable (A ω)) (hmB : ∀ ω, Measurable (B ω))
    (hm : ∀ (p : ℝ), AEMeasurable (fun ω =>
      ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t-p*A ω t)) ∂ν ω) P)
    (hfin : (∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t)) ∂ν ω ∂P) ≠ ⊤) :
    Tendsto (fun p : ℝ => ∫⁻ ω, ∫⁻ t,
      ENNReal.ofReal (Real.exp (B ω t-p*A ω t)) ∂ν ω ∂P)
      atTop (𝓝 (∫⁻ ω, ∫⁻ t,
        (if A ω t = 0 then ENNReal.ofReal (Real.exp (B ω t)) else 0) ∂ν ω ∂P)) := by sorry

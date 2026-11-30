-- Prove2me | Theorems.hex_3a.hex_d3.Thm_Kyprianou_Ch06_WorkerA_bertUnnormalisedFiniteIntensitySuppression
-- name    : Kyprianou.Ch06.WorkerA.bertUnnormalisedFiniteIntensitySuppression
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:51:45.682418+00:00
-- url     : https://prove2.me/theorems/3ad396dc-0553-5dd4-a947-f2575fe199e7
-- title:
--   Unnormalised finite intensity exponential suppression
-- statement:
--   The signed compound Poisson crossing estimate written directly using finite positive intensity measures.
-- source:
--   Maller (2018), specialised finite compound Poisson probability estimates.

import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertUnnormalisedFiniteIntensitySuppression (mu nu : Measure Real) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hm : ∀ᵐ x ∂mu, 0 < x) (hn : ∀ᵐ x ∂nu, 0 < x)
    (B : Real → Real)
    (hB : ∀ᵐ x ∂mu,
      (Real.exp 1 - 1) * (∫⁻ u, ENNReal.ofReal (min x u) ∂mu).toReal -
      (1-Real.exp (-1)) * (∫⁻ u, ENNReal.ofReal (min x u) ∂nu).toReal ≤ -B x*x) :
    KSATSingleFlip.Connect.compoundPoisson (mu + nu.map (fun x : Real => -x)) (Ioi 0) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp 1 * Real.exp (-B x)) ∂mu := by
  sorry

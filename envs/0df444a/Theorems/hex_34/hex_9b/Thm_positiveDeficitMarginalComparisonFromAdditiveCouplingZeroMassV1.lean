-- Prove2me | Theorems.hex_34.hex_9b.Thm_positiveDeficitMarginalComparisonFromAdditiveCouplingZeroMassV1
-- name    : positiveDeficitMarginalComparisonFromAdditiveCouplingZeroMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:20:43.335482+00:00
-- url     : https://prove2.me/theorems/349b68bc-0479-5898-aff7-73798e1a37d3
-- title:
--   Positive exponential-deficit marginals under a finite-jump additive coupling
-- statement:
--   Let X and Y be real random variables on the same probability space and suppose X=Y+C almost surely for a measurable perturbation C. If the chance that C vanishes is at least exp(-r), then for each b≥0 the absolute difference of the integrals of the test equal to 1-exp(-b x) on x>0 and zero elsewhere, against the actual laws of X and of Y, is at most r. For a compound Poisson perturbation up to time t, the lower bound on zero mass comes from the event of no Poisson jumps, taking r equal to the rate times t. There may be additional zero outcomes due to cancellation.
-- source:
--   Kyprianou (2006), correction of Theorem 7.11: measurable marginal comparison under a finite-jump coupling

import Theorems.hex_3d.hex_f0.Thm_boundedTestIntegralDifferenceLeExceptionalEventMassV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Linarith

open Set MeasureTheory Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem positiveDeficitMarginalComparisonFromAdditiveCouplingZeroMassV1
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y C : Ω → ℝ) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hC : Measurable C)
    (hAdd : ∀ᵐ w ∂P, X w = Y w + C w)
    (r b : ℝ) (hb : 0 ≤ b)
    (h0 : ENNReal.ofReal (Real.exp (-r)) ≤ P {w | C w = 0}) :
    |(∫ x, if 0 < x then 1 - Real.exp (-(b*x)) else 0 ∂(P.map X)) -
      (∫ x, if 0 < x then 1 - Real.exp (-(b*x)) else 0 ∂(P.map Y))| ≤ r := by sorry

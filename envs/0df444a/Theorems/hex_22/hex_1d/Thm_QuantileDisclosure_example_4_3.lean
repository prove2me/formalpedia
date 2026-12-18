-- Prove2me | Theorems.hex_22.hex_1d.Thm_QuantileDisclosure_example_4_3
-- name    : QuantileDisclosure.example_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:50.209221+00:00
-- url     : https://prove2.me/theorems/221df793-a43f-50e6-83cd-660d0ff9d684
-- title:
--   Example 4.3 — hinge revenue from a Bernoulli type
-- statement:
--   For every $c\in(0,1)$, the valuation $v(\theta,\omega)=\theta(1-\omega)+\omega$ satisfies Assumption 1, and for a Bernoulli type with mean $c$, $h_{v,D}(x)=\max\{c,x\}$ for every $x\in[0,1]$.
--
--   Differences from the source:
--   - reading: increasing in quality → non-decreasing in quality; reason: the displayed valuation is constant in quality at $\theta=1$
-- source:
--   arXiv:2602.01066v1, Example 4.3, p. 18 (PDF 18)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open MeasureTheory
open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Example 4.3 (p. 18). -/
theorem example_4_3 (c : Quality) (hc0 : 0 < (c : ℝ)) (hc1 : (c : ℝ) < 1) :
    IsLinearValuation hingeValuation ∧
      ∀ D : ProbabilityMeasure Quality, IsBernoulli01 c D →
        ∀ x : Quality,
          postedPriceRevenue hingeValuation D x = ENNReal.ofReal (hinge c x) := by sorry

end QuantileDisclosure

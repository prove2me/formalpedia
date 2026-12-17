-- Prove2me | Theorems.hex_0b.hex_03.Thm_AnonPricingLarge_finite_order_statistic_bounds
-- name    : AnonPricingLarge.finite_order_statistic_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:28:10.092052+00:00
-- url     : https://prove2.me/theorems/0b039d20-117d-5bcb-b9a6-2e7809986fe7
-- title:
--   Finite Poisson approximation for a heterogeneous order statistic
-- statement:
--   Fix a positive integer $j$ and independent real-valued observations. At a threshold $p$, suppose every marginal CDF is at least $1-\delta$, where $0\le\delta\le1/(4j)$. Let $D_j$ denote the probability of fewer than $j$ exceedances and put $\widehat D_j=D_1\sum_{t<j}(-\log D_1)^t/t!$. Then
--   $$(1-\delta j)\widehat D_j\le D_j\le(1+2\delta j)\widehat D_j.$$
--
--   The finite estimate applies also to an empty sample and supplies the probabilistic part of the large-market convergence result. The threshold may be any real number.
-- source:
--   Y. Jin and Y. Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Proposition 3, pp. 12–14, first assertion, with the same proof for all real thresholds.

import Definitions.hex_01.hex_45.Def_AnonPricingLarge_approxOrderStat
open MeasureTheory Set AnonPricingLarge

theorem AnonPricingLarge.finite_order_statistic_bounds (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (j : ℕ) (δ p : ℝ)
    (hj : 1 ≤ j) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / (4*(j:ℝ)))
    (hF : ∀ i, 1-δ ≤ (F i : Measure ℝ).real (Iic p)) :
    (1-δ*j)*approxOrderStat F j p ≤ orderStatCDF F j p ∧
    orderStatCDF F j p ≤ (1+2*δ*j)*approxOrderStat F j p := by sorry

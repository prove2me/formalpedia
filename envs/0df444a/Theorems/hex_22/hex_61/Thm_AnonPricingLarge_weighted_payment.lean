-- Prove2me | Theorems.hex_22.hex_61.Thm_AnonPricingLarge_weighted_payment
-- name    : AnonPricingLarge.weighted_payment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:29.205722+00:00
-- url     : https://prove2.me/theorems/22617d51-b6f6-540c-997c-554cc7f40387
-- title:
--   Interim payment bound for a value-dependent cost
-- statement:
--   Suppose the integrable interim payment $P$ and allocation probability $X$ satisfy incentive compatibility at all nonnegative values, with participation at zero. Let $Y$ be a nonnegative integrable function of the value. If every threshold price satisfies $\int_{[t,\infty)}(t-Y(v))\,dF(v)\le B$ for $B\ge0$, then
--   $$\mathbb E[P(v)-Y(v)X(v)]\le B.$$
--   This permits allocation-weighted comparisons with finitely many quantile thresholds, including for laws with atoms.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 2, interim incentive and participation inequalities, and Sections 3.1–3.3, revenue-curve argument. Auxiliary threshold bound.

import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
open AnonPricingLarge MeasureTheory Set

theorem AnonPricingLarge.weighted_payment (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : IsValueLaw μ)
    (X P Y : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hY : Integrable Y μ) (hy : ∀ᵐ t ∂μ, 0 ≤ Y t)
    (hp : Integrable P μ) (hx : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1)
    (hic : ∀ t r, 0 ≤ t → 0 ≤ r → t*X r-P r ≤ t*X t-P t) (hir : P 0 ≤ 0)
    (hb : ∀ t, 0 ≤ t → (∫ v in Ici t, (t-Y v) ∂μ) ≤ B) :
    (∫ t, P t-Y t*X t ∂μ) ≤ B := by sorry

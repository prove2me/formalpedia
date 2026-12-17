-- Prove2me | Theorems.hex_1c.hex_4c.Thm_BKMultiUnit_order_statistic_moments
-- name    : BKMultiUnit.order_statistic_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:32:00.439254+00:00
-- url     : https://prove2.me/theorems/1c4c1a44-051c-5519-b9b6-88491251d22d
-- title:
--   Mean and variance of the uniform order statistic
-- statement:
--   Let $Q$ be the $m$-th smallest among $N$ independent uniform quantiles. Its mean and centered second moment satisfy
--   $$
--   u=\mathbb E Q=\frac{m}{N+1},\qquad \mathbb E[(Q-u)^2]=\frac{u(1-u)}{N+2}.
--   $$
--   These moments control the concentration of the price quantile in the large-market revenue formulas.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Section 4.3, p. 19 (order-statistic density), and the mean and concentration step of the proof of Theorem 4.2, p. 24. The variance follows by integrating the same beta density.

import Definitions.hex_18.hex_68.Def_BKMultiUnit_orderStatLaw

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.order_statistic_moments {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) :
    let u : ℝ := m / ((N : ℝ) + 1)
    (∫ q : ℝ, q ∂orderStatLaw m N) = u ∧
    (∫ q : ℝ, (q-u)^2 ∂orderStatLaw m N) = u*(1-u)/((N:ℝ)+2) := by sorry

-- Prove2me | Theorems.hex_01.hex_c7.Thm_AnonPricingLarge_equation_12
-- name    : AnonPricingLarge.equation_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:29.090483+00:00
-- url     : https://prove2.me/theorems/01c7b2bd-4d4e-5c28-b8cb-7afee64e024f
-- title:
--   Equation (12) — $\beta_k=\frac{1/k}{1-k^k/(k!e^k)}\le\frac{1/k}{1-1/\sqrt{2\pi k}}$
-- statement:
--   **Equation (12).** For every $k\ge1$, the point $\beta_k$ where the worst case's first-order statistic equals $e^{-k}$ satisfies
--   $$\beta_k=\frac{1/k}{1-k^k/(k!\,e^k)}\ \le\ \frac{1/k}{1-1/\sqrt{2\pi k}}.$$
--
--   Differences from the source:
--   - reading: β := D_1^{−1}(e^{−k}) for 'the worst case instance F*', whose first-order statistic solves (7) → betaStar k = inf{x > 1/k : D*_k(x) = e^{−k}} with D*_k = e^{−λ*_k} from (7); reason: the paper never constructs F* as an instance; (7) and (9) are its defining equations
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, equation (12), p. 16

import Mathlib
import Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Equation (12) (explicit formula for `β`).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.3, equation (12), p. 16:
"we actually have an explicit formula for `β`: `β = (1/k)/(1 − k^k/(k!·e^k)) ≤ (1/k)/(1 − 1/√(2πk))`."

For every `k ≥ 1`, `β_k = D*_k^{−1}(e^{−k})` equals `(1/k)/(1 − k^k/(k!·e^k))`, and this is at most `(1/k)/(1 − 1/√(2πk))`.

**Formalization Note.** `β` is the point of the worst case's first-order statistic `D*_k` (defined from (7)) where
`D*_k = e^{−k}`; `F*` itself is never constructed by the paper. -/
theorem equation_12 (k : ℕ) (hk : 1 ≤ k) :
    betaStar k = (1 / (k : ℝ)) / (1 - (k : ℝ) ^ k / ((Nat.factorial k : ℝ) * Real.exp k)) ∧
    (1 / (k : ℝ)) / (1 - (k : ℝ) ^ k / ((Nat.factorial k : ℝ) * Real.exp k)) ≤
      (1 / (k : ℝ)) / (1 - 1 / Real.sqrt (2 * Real.pi * k)) := by sorry

end AnonPricingLarge

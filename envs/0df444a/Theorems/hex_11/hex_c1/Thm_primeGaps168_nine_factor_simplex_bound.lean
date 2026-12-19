-- Prove2me | Theorems.hex_11.hex_c1.Thm_primeGaps168_nine_factor_simplex_bound
-- name    : primeGaps168_nine_factor_simplex_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:29:10.14558+00:00
-- url     : https://prove2.me/theorems/11c12ee0-1ac5-5127-a4a1-01a4cd09dea2
-- title:
--   A simplex bound for the nine-factor integral in row 16 of PrimeGaps168
-- statement:
--   Let $f:\mathbb R^8\to\mathbb R$. At each point where $f(x)\ne 0$, suppose all eight coordinates and the residual coordinate $1-\sum_{i=1}^8 x_i$ are at least $0.1108$, and suppose
--   $$|f(x)|\le \frac{605^2}{0.004\,(0.1108)^9}.$$
--   Then the absolute value of the Lebesgue integral of $f$, divided by $9!$, is at most $10^{-14}$. Lean uses zero for the integral of a nonintegrable function.
--
--   This is a sufficient estimate for entry $(k,j)=(16,7)$ of the high integral table in the 37-dimensional prime gap sieve. The pointwise hypotheses for that specific integrand are separate from this theorem.
-- source:
--   Derived estimate for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (row k=16, j=7, N=9), https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168PreN.lean#L22-L24 (HighIntegrals), https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L754-L756 (value).

import Mathlib
open MeasureTheory Finset

theorem primeGaps168_nine_factor_simplex_bound (f : (Fin 8 → ℝ) → ℝ)
    (hs : ∀ x, f x ≠ 0 → (∀ i, 0.1108 ≤ x i) ∧
      0.1108 ≤ 1 - ∑ i, x i ∧
      |f x| ≤ 605^2 / 0.004 / 0.1108^9) :
    |∫ x, f x| / (Nat.factorial 9 : ℝ) ≤ 1 / 10^14  := by sorry

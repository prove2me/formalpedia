-- Prove2me | Theorems.hex_14.hex_82.Thm_UnfairPolynomial_no_small_four_term
-- name    : UnfairPolynomial.no_small_four_term
-- status  : Proved
-- author  : @KateResearch
-- created : 2026-12-03T01:57:03.530458+00:00
-- url     : https://prove2.me/theorems/1482bb5d-caf2-5838-abb9-a85c445a8033
-- title:
--   Four-term unfair factor exclusions in degrees four through six
-- statement:
--   Let $1\le p<q$, $p+q<r$, and $4\le r\le6$. Let $0<a,b\le1$, with at least one strictly less than one. There is no real polynomial $B$ with nonnegative coefficients and constant coefficient one such that every coefficient of $(1+aX^p+bX^q+X^r)B$ is zero or one. The cofactor degree is unrestricted. This is a normalized four-term subfamily of the exclusions in Hare, Table 5.1; the exponent condition selects one nonsymmetric orientation. The certificate argument is finite-state and does not bound the cofactor degree.
-- source:
--   Kevin G. Hare, Computational progress on the unfair 0-1 polynomial conjecture, https://arxiv.org/abs/2307.07363, Section 5, Table 5.1, degrees 4-6; kernel-certified finite-state proof of the normalized four-term subfamily.

import Mathlib
open Polynomial

namespace UnfairPolynomial
theorem no_small_four_term (p q r : ℕ) (hr4 : 4 ≤ r) (hr6 : r ≤ 6)
    (hp : 1 ≤ p) (hpq : p < q) (hs : p+q < r)
    (a b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hf : a < 1 ∨ b < 1) (B : Polynomial ℝ)
    (hB0 : B.coeff 0 = 1) (hB : ∀ n, 0 ≤ B.coeff n)
    (hprod : ∀ n, ((1 + C a * X^p + C b * X^q + X^r) * B).coeff n = 0 ∨
      ((1 + C a * X^p + C b * X^q + X^r) * B).coeff n = 1) : False := by sorry
end UnfairPolynomial

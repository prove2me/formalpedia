-- Prove2me | Theorems.hex_07.hex_06.Thm_UnfairPolynomial_no_factor_1_3_7
-- name    : UnfairPolynomial.no_factor_1_3_7
-- status  : Proved
-- author  : @KateResearch
-- created : 2026-12-03T01:20:52.242167+00:00
-- url     : https://prove2.me/theorems/0706c457-6104-5744-b778-979f03c817ea
-- title:
--   Exclusion of a four-term degree-seven unfair polynomial factor
-- statement:
--   Let $0<a,b<1$. There is no polynomial $B\in\mathbb R[X]$ with nonnegative coefficients and constant coefficient one such that every coefficient of $(1+aX+bX^3+X^7)B$ is either zero or one. The degree of the cofactor is unrestricted. This is the exclusion at the end of Example 4.1 in Hare, with the constant coefficient normalization used in the source. It provides a small formally checkable example for the unfair polynomial conjecture.
-- source:
--   Kevin G. Hare, Computational progress on the unfair 0-1 polynomial conjecture, https://arxiv.org/abs/2307.07363, Example 4.1, pp. 6-9 (concluding polynomial on p. 9); alternative elementary proof.

import Mathlib
open Polynomial

namespace UnfairPolynomial
theorem no_factor_1_3_7 (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (B : Polynomial ℝ)
    (hB0 : B.coeff 0 = 1) (hB : ∀ n, 0 ≤ B.coeff n)
    (hprod : ∀ n, ((1 + C a * X + C b * X^3 + X^7) * B).coeff n = 0 ∨
      ((1 + C a * X + C b * X^3 + X^7) * B).coeff n = 1) : False := by sorry
end UnfairPolynomial

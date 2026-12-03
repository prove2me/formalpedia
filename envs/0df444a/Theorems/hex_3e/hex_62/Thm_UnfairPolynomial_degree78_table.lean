-- Prove2me | Theorems.hex_3e.hex_62.Thm_UnfairPolynomial_degree78_table
-- name    : UnfairPolynomial.degree78_table
-- status  : Proved
-- author  : @KateResearch
-- created : 2026-12-03T02:40:31.501133+00:00
-- url     : https://prove2.me/theorems/3e6219e7-a675-5226-b8ef-a8fb2d1ef5fa
-- title:
--   Certified exclusion table for four-term factors of degrees seven and eight
-- statement:
--   For positive interior coefficients $a,b\le 1$, consider $A=1+aX^p+bX^q+X^r$. The formal statement lists 36 normalized exponent and coefficient-tag tuples $(r,p,q,i,j)$, where tag 1 means coefficient one and tag 2 means strictly between zero and one. In these cases no real polynomial with nonnegative coefficients and constant coefficient one can multiply A to a binary polynomial. The cofactor degree is unrestricted. This is a finite-state formalization of a subfamily of previously computationally excluded factors in Hare, Table 5.1, not a novelty claim.
-- source:
--   Kevin G. Hare, Computational progress on the unfair 0-1 polynomial conjecture, https://arxiv.org/abs/2307.07363, Section 5, Table 5.1; kernel-certified finite-state proof of 36 normalized four-term patterns.

import Mathlib
open Polynomial

namespace UnfairPolynomial
theorem degree78_table (p q r : ℕ) (hp : 1 ≤ p) (hpq : p < q) (hqr : q < r)
    (a b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hgood : (r,p,q,if a=1 then 1 else 2,if b=1 then 1 else 2) ∈
      ([(7,1,2,1,2),
      (7,1,2,2,1),
      (7,1,2,2,2),
      (7,1,3,1,2),
      (7,1,3,2,1),
      (7,1,4,1,2),
      (7,1,4,2,1),
      (7,1,4,2,2),
      (7,1,5,1,2),
      (7,1,5,2,1),
      (7,1,5,2,2),
      (7,2,3,1,2),
      (7,2,3,2,1),
      (7,2,3,2,2),
      (7,2,4,2,1),
      (8,1,2,1,2),
      (8,1,2,2,1),
      (8,1,2,2,2),
      (8,1,3,1,2),
      (8,1,3,2,1),
      (8,1,4,1,2),
      (8,1,4,2,1),
      (8,1,4,2,2),
      (8,1,5,1,2),
      (8,1,5,2,1),
      (8,1,5,2,2),
      (8,1,6,1,2),
      (8,1,6,2,1),
      (8,1,6,2,2),
      (8,2,3,1,2),
      (8,2,3,2,1),
      (8,2,5,1,2),
      (8,2,5,2,1),
      (8,2,5,2,2),
      (8,3,4,1,2),
      (8,3,4,2,2)] : List (Nat × Nat × Nat × Nat × Nat)))
    (B : Polynomial ℝ) (hB0 : B.coeff 0 = 1) (hB : ∀ n, 0 ≤ B.coeff n)
    (hprod : ∀ n, ((1 + C a * X^p + C b * X^q + X^r) * B).coeff n = 0 ∨
      ((1 + C a * X^p + C b * X^q + X^r) * B).coeff n = 1) : False := by sorry
end UnfairPolynomial
